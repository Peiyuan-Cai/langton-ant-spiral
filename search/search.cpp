// Variable-length patch search for a Langton ant that joins a fixed spiral lap.
// Only candidates with a successful forward replay are saved. See README.md here.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
const int N = 128, M = N * N, O = 64 * N + 64;
const int delta[4] = {N, 1, -N, -1};
int X(int p) {
    return p % N - 64;
}
int Y(int p) {
    return p / N - 64;
}
int cell(int x, int y) {
    return O + x + N * y;
}
int partner(int p) {
    return p + (X(p) < 0 ? 2 : -2) + (Y(p) < 0 ? 2 * N : -2 * N);
}
struct State {
    array<unsigned char, M> b{};
    int p, d;
    void step() {
        d = (d + 1 + (b[p] << 1)) & 3;
        b[p] ^= 1;
        p += delta[d];
    }
    int count() const { return accumulate(b.begin(), b.end(), 0); }
    void read(string fn, int &t) {
        ifstream f(fn);
        int x, y, n;
        if (!(f >> t >> x >> y >> d >> n))
            throw runtime_error(fn);
        if (t < 0 || t >= 200000 || d < 0 || d > 3 || n < 0 || n > M || x < -60 || x > 60 ||
            y < -60 || y > 60)
            throw runtime_error("invalid header");
        p = cell(x, y);
        while (n--) {
            if (!(f >> x >> y) || x < -60 || x > 60 || y < -60 || y > 60 || b[cell(x, y)])
                throw runtime_error("invalid black cell");
            b[cell(x, y)] = 1;
        }
    }
    void save(string fn, int t) const {
        ofstream f(fn);
        if (!f)
            throw runtime_error(fn);
        f << t << " " << X(p) << " " << Y(p) << " " << d << " " << count() << "\n";
        for (int q = 0; q < M; q++)
            if (b[q])
                f << X(q) << " " << Y(q) << "\n";
    }
};
struct Visit {
    int p, d;
};
// The exit is the first pose *outside* this visit to the patch.
struct Excursion {
    Visit enter, exit;
};
struct Patch {
    int x, y, w, h, kind;
};
struct Solver {
    State s, ref;
    int T, n;
    vector<Visit> path;
    vector<Excursion> portals;
    bool care[M]{}, inside[M]{};
    unsigned char cur[M]{}, initial[M]{};
    vector<int> outer;
    int hist[200000], top, totalInside;
    int extension, maxAdds, adds, limit, cost;
    long long budget, nodes;
    vector<int> sites;
    int best;
    vector<State> accept;
    vector<int> times;
    long long accepted;
    mt19937_64 rng;
    int style, filter, pivot;
    uint64_t mask;
    unordered_set<uint64_t> done;
    uint64_t fast() {
        mask ^= mask << 13;
        mask ^= mask >> 7;
        mask ^= mask << 17;
        return mask;
    }
    void init(string reference, string fn, int k) {
        if (k < 0 || k > 8)
            throw runtime_error("k outside supported range");
        s.read(fn, T);
        int t;
        ref.read(reference, t);
        // The first lap defines the footprint. Advance the reference to lap k.
        bool f0[M]{};
        for (int r = 0; r < max(1, k); r++) {
            State a = ref;
            for (int i = 0; i < 2488 + 128 * r; i++) {
                if (ref.p < N || ref.p >= M - N || abs(X(ref.p)) >= 62)
                    throw runtime_error("reference bounds");
                if (r == 0)
                    f0[ref.p] = 1;
                ref.step();
            }
            if (k == 0)
                ref = a;
        }
        for (int q = 0; q < M; q++) {
            int p = q;
            for (int i = 0; i < k; i++)
                p = partner(p);
            // Both coordinates reach {-2,-1,0,1} in at most 32 moves.
            for (int i = 0; i < 35; i++) {
                care[q] |= f0[p];
                p = partner(p);
            }
        }
        reset(s, T);
    }
    void reset(const State &a, int t) {
        if (t < 0 || t >= 200000)
            throw runtime_error("prefix length");
        s = a;
        T = t;
        n = s.count();
        path.clear();
        State st = s;
        for (int i = 0; i <= T; i++) {
            if (st.p < N || st.p >= M - N || abs(X(st.p)) >= 62)
                throw runtime_error("prefix bounds");
            path.push_back({st.p, st.d});
            if (i < T)
                st.step();
        }
        check(st);
    }
    void check(const State &st) const {
        if (st.p != ref.p || st.d != ref.d)
            throw runtime_error("pose mismatch");
        for (int q = 0; q < M; q++)
            if (care[q] && st.b[q] != ref.b[q])
                throw runtime_error("colour mismatch");
    }
    void found(int used) {
        for (int p : outer)
            if (care[p]) {
                if (cur[p] == 2)
                    used += ref.b[p];
                else if (cur[p] != ref.b[p])
                    return;
            }
        if (used > best)
            return;
        State a = s;
        for (int p : sites)
            a.b[p] = cur[p] == 2 ? (care[p] ? ref.b[p] : 0) : initial[p];
        if (a.b == s.b || T + top - totalInside - outsideTime >= 200000)
            return;
        if (used < best && used < cost) {
            best = used;
            limit = used;
            accept.clear();
            times.clear();
            accepted = 0;
        }
        accepted++;
        int slot = (int)accept.size();
        if (slot < 32) {
            accept.push_back(a);
            times.push_back(T + top - totalInside - outsideTime);
        } else if ((slot = rng() % accepted) < 32) {
            accept[slot] = a;
            times[slot] = T + top - totalInside - outsideTime;
        }
    }

    static constexpr int MAXE = 1024;
    int ready[4 * M]{}, porthist[MAXE], ind[MAXE], tail[M], stamp[M], epoch;
    int idx[MAXE], num;
    vector<int> succ[MAXE], born[MAXE];
    int tstamp[M], duration[MAXE], required, chosen[MAXE], outsideTime;
    bool mandatory[MAXE];
    int release[M], mapt[200000];
    int runLimit;
    inline bool available(int p) { return !care[p] && (!release[p] || chosen[release[p] - 1]); }
    // Cut the unedited trajectory into outside segments. Two segments touching
    // a common cell must retain their order. Edges between successive users
    // suffice. Segment num-1 is the fixed suffix, possibly empty.
    void agenda() {
        ++epoch;
        num = portals.size();
        for (int i = 0; i < num; i++) {
            ind[i] = 0;
            succ[i].clear();
            born[i].clear();
            duration[i] = chosen[i] = 0;
            mandatory[i] = false;
            idx[i] = 4 * portals[i].exit.p + portals[i].exit.d;
            ready[idx[i]] = 0;
        }
        int i = -1;
        bool prev = false;
        for (int t = 0; t < T; t++) {
            int p = path[t].p;
            if (inside[p]) {
                mapt[t] = -2;
                prev = true;
                continue;
            }
            if (prev) {
                i++;
                prev = false;
            }
            mapt[t] = i;
            if (i < 0) {
                tstamp[p] = epoch;
                continue;
            }
            duration[i]++;
            if (care[p])
                mandatory[i] = true;
            if (tstamp[p] != epoch && s.b[p] && !care[p])
                born[i].push_back(p);
            tstamp[p] = epoch;
            if (stamp[p] == epoch && tail[p] != i) {
                succ[tail[p]].push_back(i);
                ind[i]++;
            }
            tail[p] = i;
            stamp[p] = epoch;
        }

        // Retain segments reading future-sensitive cells, the suffix, and
        // every predecessor they need. Rebuild all other motion on the fly.
        mandatory[num - 1] = true;
        required = 0;
        outsideTime = 0;
        for (int i = num - 2; i >= 0; i--) {
            for (int p : succ[i])
                if (mandatory[p]) {
                    mandatory[i] = true;
                    break;
                }
            if (mandatory[i])
                required++;
            else
                outsideTime += duration[i];
        }
        for (int i = 0; i < num - 1; i++)
            if (mandatory[i] && !ind[i]) {
                assert(!ready[idx[i]]);
                ready[idx[i]] = 1 + i;
            }
        // Precompute the state just after each exterior cell's final retained
        // read. Its value only becomes observable once that segment ran.
        memset(release, 0, sizeof(release));
        for (int t = 0; t < T; t++) {
            int j = mapt[t];
            if (j == -2)
                continue;
            int p = path[t].p;
            if (j < 0 || mandatory[j]) {
                release[p] = j + 1;
                cur[p] ^= 1;
            }
        }
        int optionalB = 0;
        for (int i = 0; i < num - 1; i++)
            if (!mandatory[i])
                for (int p : born[i]) {
                    assert(cur[p] == 1 && !release[p] && !care[p] && !inside[p]);
                    sites.push_back(p);
                    cur[p] = 2;
                    optionalB++;
                }
        limit += optionalB;
        best += optionalB;
        cost += optionalB;
        runLimit = min(185000, totalInside + outsideTime + 1024);
    }
    inline void take(int i) {
        chosen[i] = 1;
        assert(mandatory[i]);
        required--;
        ready[idx[i]] = 0;
        for (int q : succ[i])
            if (q < num - 1 && mandatory[q] && --ind[q] == 0) {
                assert(ready[idx[q]] == 0);
                ready[idx[q]] = 1 + q;
            }
    }
    inline void undo(int i) {
        chosen[i] = 0;
        assert(mandatory[i]);
        required++;
        for (int q : succ[i])
            if (q < num - 1 && mandatory[q] && ind[q]++ == 0)
                ready[idx[q]] = 0;
        assert(!ready[idx[i]]);
        ready[idx[i]] = 1 + i;
    }
    // Unassigned editable cells have value 2. Branch only on their first
    // read. A protected exterior cell requires an eligible portal jump.
    // Backtracking. "2" means that the first read can still choose a colour.
    // Undo every cell flip and every consumption of an exterior segment on return.
    void go(int p, int d, int k, int used) {
        int mark = top, curk = k;
        while (true) {
            if (used > limit)
                break;
            if (!inside[p] && available(p)) {
                if (abs(X(p)) > 60 || abs(Y(p)) > 60)
                    break;
            } else if (!inside[p]) {
                int z = 4 * p + d;
                if (!required && z == idx[num - 1]) {
                    found(used);
                    break;
                }
                int i = ready[z] - 1;
                if (i < 0)
                    break;
                porthist[k++] = i;
                take(i);
                auto [a, b] = portals[i + 1].enter;
                p = a;
                d = b;
            }
            if (++nodes > budget || top >= runLimit)
                break;
            if (cur[p] == 2) {
                int bit = s.b[p];
                bool A = bit;
                if (style == 1)
                    bit = 0;
                else if (style == 2)
                    bit ^= (fast() % (A ? 4 : 32) == 0);
                else if (style == 3)
                    bit ^= (fast() % (A ? 8 : 80) == 0);
                else if (style >= 4 && p == pivot)
                    bit ^= 1;
                for (int i = 0; i < 2; i++) {
                    int c = bit ^ i;
                    if (used + c > limit || nodes > budget || (c == 1 && !A && adds == maxAdds))
                        continue;
                    int e = (d + 1 + (c << 1)) & 3, q = p + delta[e];
                    if (!inside[q] && !available(q) && !ready[q * 4 + e] &&
                        (required || 4 * q + e != idx[num - 1]))
                        continue;
                    initial[p] = c;
                    cur[p] = 1 - c;
                    hist[top++] = p;
                    adds += (!A) & c;
                    go(q, e, k, used + c);
                    adds -= (!A) & c;
                    --top;
                    cur[p] = 2;
                }
                break;
            }
            int e = (d + 1 + (cur[p] << 1)) & 3;
            hist[top++] = p;
            cur[p] ^= 1;
            p += delta[e];
            d = e;
        }
        while (top > mark)
            cur[hist[--top]] ^= 1;
        while (k > curk)
            undo(porthist[--k]);
    }
    // The outer box surrounds a smaller editable subset. The latter may be
    // rectangular, diamond-shaped, elliptical or a diagonal strip.
    bool patch(Patch z, long long fuel, int margin = 0) {
        memcpy(cur, s.b.data(), M);
        auto [x, y, w, h, kind] = z;
        nodes = 0;
        if (x - extension < -60 || y - extension < -60 || x + w + extension > 61 ||
            y + h + extension > 61)
            return false;
        for (int i : outer)
            inside[i] = false;
        outer.clear();
        for (int i = -extension; i < w + extension; i++)
            for (int j = -extension; j < h + extension; j++) {
                int p = cell(x + i, y + j);
                inside[p] = true;
                cur[p] = s.b[p];
                outer.push_back(p);
            }
        sites.clear();
        cost = 0;
        for (int i = 0; i < w; i++)
            for (int j = 0; j < h; j++) {
                if (kind == 1 && abs(2 * i - w + 1) * h + abs(2 * j - h + 1) * w > w * h)
                    continue;
                if (kind == 2 && (2 * i - w + 1) * (2 * i - w + 1) * h * h +
                                         (2 * j - h + 1) * (2 * j - h + 1) * w * w >
                                     w * w * h * h)
                    continue;
                if (kind >= 3 && abs((2 * i - w + 1) * h +
                                     (kind == 3 ? 1 : -1) * (2 * j - h + 1) * w) > w * h / 2)
                    continue;
                int p = cell(x + i, y + j);
                inside[p] = true;
                if (filter && !s.b[p] && p != pivot && int(fast() % 100) < filter)
                    continue;
                sites.push_back(p);
                cur[p] = 2;
                cost += s.b[p];
            }
        if ((cost + margin < 0 && cost == 0) || inside[ref.p])
            return false;
        portals.clear();
        int lo = -1;
        totalInside = 0;
        for (int i = 0; i <= T; i++) {
            if (inside[path[i].p]) {
                if (lo < 0)
                    lo = i;
            } else if (lo >= 0) {
                portals.push_back({path[lo], path[i]});
                totalInside += i - lo;
                lo = -1;
            }
        }
        if (portals.empty())
            return false;
        if (style <= 1 && filter == 0) {
            uint64_t h = cell(x, y) * 19 + w + (z.h & 1) + 4096 * extension + 39027 * kind +
                         1729 * maxAdds + margin * 313;
            auto push = [&](int q) { h = (h ^ uint64_t(q)) * 1099511628211ULL; };
            push(style);
            push(outer.size());
            push(sites.size());
            for (int p : outer)
                if (s.b[p])
                    push(p);
            for (auto z : portals) {
                push(4 * z.enter.p + z.enter.d);
                push(4 * z.exit.p + z.exit.d);
            }
            // A hash collision can miss an improvement, but cannot certify a false seed.
            if (!done.emplace(h).second)
                return false;
        }
        accepted = adds = 0;
        times.clear();
        accept.clear();
        nodes = top = 0;
        budget = fuel;
        limit = best = cost + margin;
        if (portals.size() > MAXE)
            return false;
        agenda();
        go(portals[0].enter.p, portals[0].enter.d, 0, 0);
        for (int i = 0; i < num - 1; i++)
            ready[idx[i]] = 0;
        return !accept.empty();
    }
};

uint64_t zob[M];
uint64_t hashstate(const State &a) {
    uint64_t z = 0;
    for (int i = 0; i < M; i++)
        if (a.b[i])
            z ^= zob[i];
    return z;
}
struct Node {
    vector<int> cells, last;
    int T, parent, tried = 0;
};
int main(int argc, char **argv) {
    static Solver b;
    if (argc != 9) {
        cerr << "usage: search 741.in seed.in k output_prefix iterations rng_seed slack "
                "node_budget\n";
        return 1;
    }
    b.init(argv[1], argv[2], stoi(argv[3]));
    string out = argv[4];
    const int reps = stoi(argv[5]), seed = stoi(argv[6]), max_extra = stoi(argv[7]);
    int fuel = stoi(argv[8]);
    if (reps < 1 || reps > 10000000 || max_extra < 0 || max_extra > 1000 || seed < 0 ||
        seed > 2000000000 || fuel < 1 || !b.n)
        throw runtime_error("invalid search parameters");
    mt19937_64 rng(seed);
    b.rng.seed(seed + 22);
    for (auto &i : zob)
        i = rng();
    auto ri = [&](int n) { return rng() % n; };
    // Keep alternatives in buckets by population. A new best restarts
    // the active buckets. Keep parent indices so an entire route can be saved.
    int best = b.n, root = 0;
    bool improve = false;
    vector<Node> pool;
    unordered_set<uint64_t> seen;
    map<int, vector<int>> bucket;
    auto insert = [&](const State &a, int t, int parent) {
        uint64_t code = hashstate(a);
        if (!seen.emplace(code).second)
            return false;
        Node e;
        e.T = t;
        e.parent = parent;
        for (int p = 0; p < M; p++) {
            if (a.b[p])
                e.cells.push_back(p);
            if (parent >= 0 && b.s.b[p] != a.b[p])
                e.last.push_back(p);
        }
        int id = pool.size(), v = e.cells.size();
        if (v < best) {
            improve = true;
            best = v;
            root = id;
            bucket.clear();
            State test = a;
            for (int r = 0; r < t; r++) {
                if (test.p < N || test.p >= M - N || abs(X(test.p)) >= 62)
                    throw runtime_error("result bounds");
                test.step();
            }
            b.check(test);
            a.save(out + to_string(v) + ".in", t);
            cout << "hit " << v << " t " << t << " index " << id << " tree:";
            for (int j = parent; j != -1; j = pool[j].parent)
                cout << " " << j;
            cout << endl;
            ofstream h(out + to_string(v) + ".hist");
            for (int j = parent; j != -1; j = pool[j].parent) {
                h << j << " " << pool[j].T << " " << pool[j].cells.size();
                for (int p : pool[j].cells)
                    h << " " << p;
                h << "\n";
            }
        }
        pool.push_back(move(e));
        bucket[v].push_back(id);
        return true;
    };
    insert(b.s, b.T, -1);
    long long nodes = 0;
    int num = 0, sol = 0;
    for (int t = 0; t < reps; t++) {
        int base = root;
        if (ri(10) < 9) {
            int r = ri(100);
            int n = min(max_extra, (r < 29 ? 0 : r < 61 ? 1 : r < 83 ? 2 : r < 95 ? 3 : 4));
            while (n && !bucket[best + n].size())
                n--;
            auto &cand = bucket[best + n];
            if (!cand.size())
                continue;
            base = cand[ri(cand.size())];
            for (int k = 0; k < 6; k++) {
                int c = cand[ri(cand.size())];
                if (pool[c].tried < pool[base].tried)
                    base = c;
            }
        }
        pool[base].tried++;
        auto cells = pool[base].cells;
        auto last = pool[base].last;
        State a;
        a.p = b.s.p;
        a.d = b.s.d;
        for (int p : cells)
            a.b[p] = 1;
        b.reset(a, pool[base].T);
        improve = false;
        for (int rep = 0; rep < (base == root ? 24 : 16); rep++) {
            int w = 4 + ri(6), h = 4 + ri(6);
            if (ri(2))
                swap(w, h);
            int kind = 0;
            if (ri(2) == 0) {
                kind = 1 + ri(4);
                w += 2;
                h += 2;
            }
            b.style = ri(7);
            b.filter = ri(3) == 0 ? 20 + ri(60) : 0;
            if (b.filter > 40) {
                w += 2;
                h += 2;
            }
            b.mask = rng();
            b.extension = (ri(4) == 0 ? 2 + ri(5) : ri(2));
            b.maxAdds = 2 + ri(4);
            int p = cells[ri(cells.size())];
            if (!last.empty() && base != root)
                p = last[ri(last.size())];
            b.pivot = p;
            int x = X(p) - w / 2 - 2 + int(ri(5)), y = Y(p) - h / 2 - 2 + int(ri(5));
            int maxplus =
                min(max_extra + best - b.n, ri(10) < 6 ? -1 : (ri(3) == 0 ? 0 : 1 + (ri(4) == 0)));
            if (rep < 2 && b.n > best)
                maxplus = -1;
            bool good = b.patch({x, y, w, h, kind}, fuel, maxplus);
            nodes += b.nodes;
            num++;
            if (!good)
                continue;
            sol++;
            for (int j = 0; j < (int)b.accept.size(); j++) {
                if (!last.empty() && base != root) {
                    int r = 1000;
                    for (int p : b.sites)
                        if (b.s.b[p] != b.accept[j].b[p])
                            for (int z : last)
                                r = min(r, max(abs(X(z) - X(p)), abs(Y(z) - Y(p))));
                    if (r > 3 && b.accept[j].count() >= b.n)
                        continue;
                }
                insert(b.accept[j], b.times[j], base);
                if (improve)
                    break;
            }
            if (improve)
                break;
        }
        if (t % 100 == 0 || improve) {
            cout << "iteration " << t << " best " << best << " tried " << num << " solutions "
                 << sol << " pool " << pool.size() << " active";
            for (auto &[a, c] : bucket)
                cout << " " << a << ":" << c.size();
            cout << " nodes " << nodes << " cpu " << clock() / 1e6 << endl;
        }
    }
}
