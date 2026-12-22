// Variable-length patch search for a Langton ant that joins a fixed spiral lap.
// Only candidates with a successful forward replay are saved. See README.md.
#include <bits/stdc++.h>
using namespace std;
const int N = 128, M = N * N, O = 64 * N + 64;
const int delta[4] = {N, 1, -N, -1};
int X(int p) { return p % N - 64; }
int Y(int p) { return p / N - 64; }
int cell(int x, int y) { return O + x + N * y; }
int partner(int p) { return p + (X(p) < 0 ? 2 : -2) + (Y(p) < 0 ? 2 * N : -2 * N); }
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
    // Per trajectory, index repeated reads by predecessor and flag long
    // gaps. For an exterior segment [lo,hi), only a previous visit before
    // lo creates an edge. Beyond lo+G the predecessor gap must exceed G.
    static constexpr int G = 16;
    int previous[200000], lastRead[M], nextLong[200001], marked[200001];
    int segStart[200000], segEnd[200000], memoEpoch[M];
    unsigned char col[200000];
    vector<int> births;
    vector<int> incidence[1024], forced;
    int clipped[M], mode;
    int firstRead[M], beginAt, flip, drop, drop2, horizonEnd, anchor, radius, radius2;
    bool fromPrefix[1024], down[1024], erase[1024];
    long long cuts = 0, edits = 0, gains = 0, wins = 0, raw = 0;
    inline void connect(int u, int i, int lo) {
        int t = previous[u];
        if (t < 0 || t >= lo)
            return;
        int j = mapt[t];
        if (j < 0) {
            fromPrefix[i] = true;
            return;
        }
        succ[j].push_back(i);
        incidence[j].push_back(u);
        ind[i]++;
    }
    uint64_t mask;
    unordered_set<uint64_t> done;
    uint64_t fast() {
        mask ^= mask << 13;
        mask ^= mask >> 7;
        mask ^= mask << 17;
        return mask;
    }
    void init(string reference, string fn, int k) {
        if (100 <= k && k <= 808) {
            const int kx = k / 100, ky = k % 100;
            if (kx > 8 || ky > 8)
                throw runtime_error("unsupported rectangle");
            s.read(fn, T);
            State origin;
            int t;
            origin.read(reference, t);
            State first = origin;
            bool f0[M]{};
            for (int i = 0; i < 2488; ++i) {
                if (abs(X(first.p)) > 60 || abs(Y(first.p)) > 60)
                    throw runtime_error("lap overflow");
                f0[first.p] = 1;
                first.step();
            }
            ref.p = cell(-8 - 2 * kx, 40 + 2 * ky);
            ref.d = 0;
            for (int q = 0; q < M; q++) {
                int x = X(q), y = Y(q);
                for (int i = 0; i < kx; i++)
                    x += x < 0 ? 2 : -2;
                for (int i = 0; i < ky; i++)
                    y += y < 0 ? 2 : -2;
                int r = cell(x, y);
                ref.b[q] = origin.b[r];
                for (int i = 0; i < 35; i++) {
                    care[q] |= f0[r];
                    r = partner(r);
                }
            }
            reset(s, T);
            return;
        }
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
        births.clear();
        fill(firstRead, firstRead + M, t);
        fill(lastRead, lastRead + M, -1);
        marked[0] = 0;
        State st = s;
        for (int i = 0; i <= T; i++) {
            if (st.p < N || st.p >= M - N || abs(X(st.p)) >= 62)
                throw runtime_error("prefix bounds");
            path.push_back({st.p, st.d});
            if (i < T) {
                int p = st.p;
                firstRead[p] = min(firstRead[p], i);
                previous[i] = lastRead[p];
                lastRead[p] = i;
                col[i] = st.b[p];
                marked[i + 1] = marked[i] + care[p];
                if (previous[i] < 0 && s.b[p] && !care[p])
                    births.push_back(i);
                st.step();
            }
        }
        nextLong[T] = T;
        for (int u = T; u-- > 0;)
            nextLong[u] = previous[u] >= 0 && u - previous[u] > G ? u : nextLong[u + 1];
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
        for (int p : forced)
            a.b[p] ^= 1;
        if (a.b == s.b || T + top - totalInside - outsideTime >= 200000)
            return;
        if (used < best && used < cost) {
            best = used;
            limit = used;
            accept.clear();
            times.clear();
            accepted = 0;
        }
        if (!forced.empty())
            wins++;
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
    inline bool available(int p) {
        if (care[p])
            return false;
        if (memoEpoch[p] != epoch) {
            // Optional visits form a suffix of this cell's own history.
            memoEpoch[p] = epoch;
            release[p] = 0;
            for (int t = lastRead[p]; t >= 0; t = previous[t]) {
                int i = mapt[t];
                if (i < 0 || mandatory[i]) {
                    release[p] = i + 1;
                    cur[p] = 1 - col[t];
                    break;
                }
            }
        }
        return !release[p] || chosen[release[p] - 1];
    }
    // Cut the unedited trajectory into outside segments. Two segments touching
    // a common cell must retain their order. Edges between successive users
    // suffice. Segment num-1 is the fixed suffix, possibly empty.
    // Remove an initial order ideal of exterior segments whenever it is
    // independent of the retained prefix and all protected visits. If a
    // site has a later retained visit, assign its first retained read
    // colour as the new initial colour. At that site all retained visits
    // are consecutive in the old ordered list.
    void crop() {
        forced.clear();
        if (!mode)
            return;
        int candidates[MAXE], count = 0;
        for (int i = 0; i < num; i++) {
            down[i] = fromPrefix[i] || marked[segStart[i]] != marked[segEnd[i]];
            erase[i] = false;
        }
        for (int i = 0; i < num - 1; i++)
            if (mandatory[i]) {
                if (down[i]) {
                    for (int j : succ[i])
                        down[j] = true;
                } else
                    candidates[count++] = i;
            }
        if (!count)
            return;
        raw++;
        if (mode == 1) {
            for (int k = 0; k < count; k++)
                erase[candidates[k]] = true;
        } else {
            int quantity = mode <= 3 ? 1 : 2;
            while (quantity--) {
                int pick = candidates[fast() % count];
                if (mode == 2 || mode == 4)
                    for (int r = 0; r < 4; r++) {
                        int q = candidates[fast() % count];
                        if (duration[q] < duration[pick])
                            pick = q;
                    }
                erase[pick] = true;
            }
            for (int i = num - 2; i >= 0; i--)
                if (mandatory[i] && !down[i])
                    for (int j : succ[i])
                        if (erase[j]) {
                            erase[i] = true;
                            break;
                        }
        }
        for (int i = 0; i < num; i++) {
            if (erase[i]) {
                assert(!down[i] && mandatory[i]);
                mandatory[i] = false;
                required--;
                outsideTime += duration[i];
            }
            ind[i] = 0;
        }
        int difference = 0;
        for (int i = 0; i < num; i++)
            for (int j = 0; j < (int)succ[i].size(); j++) {
                int k = succ[i][j];
                if (!mandatory[k])
                    continue;
                if (mandatory[i]) {
                    ind[k]++;
                    continue;
                }
                int t = incidence[i][j], p = path[t].p;
                assert(erase[i] && !care[p] && clipped[p] != epoch);
                clipped[p] = epoch;
                if (s.b[p] != col[t]) {
                    forced.push_back(p);
                    difference += col[t] - s.b[p];
                }
            }
        cuts++;
        edits += forced.size();
        gains += difference < 0;
        limit -= difference;
        best -= difference;
        cost -= difference;
    }
    void agenda() {
        ++epoch;
        num = portals.size();
        for (int i = 0; i < num; i++) {
            ind[i] = 0;
            succ[i].clear();
            born[i].clear();
            incidence[i].clear();
            fromPrefix[i] = false;
            duration[i] = chosen[i] = 0;
            mandatory[i] = false;
            idx[i] = 4 * portals[i].exit.p + portals[i].exit.d;
            ready[idx[i]] = 0;
        }
        fill(mapt, mapt + segStart[0], -1);
        for (int i = 0; i < num; i++) {
            int lo = segStart[i], hi = segEnd[i];
            fill(mapt + lo, mapt + hi, i);
            duration[i] = hi - lo;
            mandatory[i] = marked[lo] != marked[hi];
            for (int t = lo; t < min(lo + G, hi); t++)
                connect(t, i, lo);
            for (int t = nextLong[min(hi, lo + G)]; t < hi; t = nextLong[t + 1])
                connect(t, i, lo);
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
        crop();
        for (int i = 0; i < num - 1; i++)
            if (mandatory[i] && !ind[i]) {
                assert(!ready[idx[i]]);
                ready[idx[i]] = 1 + i;
            }
        int optionalB = 0;
        for (int t : births) {
            int p = path[t].p;
            if (inside[p] || clipped[p] == epoch)
                continue;
            int i = mapt[t];
            if (i < 0 || mandatory[i])
                continue;
            memoEpoch[p] = epoch;
            release[p] = 0;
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
                    if ((p == flip || p == drop || p == drop2) && c == A)
                        continue;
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
    bool patch(Patch z, long long fuel, int margin = 0) {
        beginAt = flip < 0 ? 0 : firstRead[flip];
        if (beginAt >= T)
            return false;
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
                if (firstRead[p] < beginAt) {
                    int t = lastRead[p];
                    while (t >= beginAt)
                        t = previous[t];
                    assert(t >= 0);
                    cur[p] = 1 - col[t];
                }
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
                if (firstRead[p] < beginAt)
                    continue;
                if (!s.b[p] && p != flip) {
                    auto dist = [&](int q) { return max(abs(X(p) - X(q)), abs(Y(p) - Y(q))); };
                    if (firstRead[p] > horizonEnd && dist(pivot) > radius && dist(anchor) > radius2)
                        continue;
                    if (filter && int(fast() % 100) < filter)
                        continue;
                }
                sites.push_back(p);
                cur[p] = 2;
                cost += s.b[p];
            }
        if (flip >= 0 && cur[flip] != 2)
            return false;
        if (drop >= 0 && cur[drop] != 2)
            return false;
        if (drop2 >= 0 && cur[drop2] != 2)
            return false;
        if (cost + margin < 0 || inside[ref.p])
            return false;
        portals.clear();
        int lo = -1;
        totalInside = 0;
        for (int i = beginAt; i <= T; i++) {
            if (inside[path[i].p]) {
                if (lo < 0) {
                    if (!portals.empty())
                        segEnd[portals.size() - 1] = i;
                    lo = i;
                }
            } else if (lo >= 0) {
                if (portals.size() >= MAXE)
                    return false;
                segStart[portals.size()] = i;
                segEnd[portals.size()] = T;
                portals.push_back({path[lo], path[i]});
                totalInside += i - lo;
                lo = -1;
            }
        }
        if (portals.empty())
            return false;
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
// Store an inexpensive representative for each local trajectory observed at
// each original mark. The signature is a heuristic, never a proof of identity.
struct Entry {
    int id, n, visits = 0, birth = 0;
    bool removed = false;
};
struct Node {
    int t, n, parent, turn;
    vector<int> cells, delta;
};
struct Location {
    int site, least;
    vector<Entry> entries;
    unordered_map<uint64_t, int> slot;
    int tried = 0;
};
int main(int argc, char **argv) {
    if (argc < 9)
        throw runtime_error(
            "profile 741.in start.in k out iterations seed slack fuel [warm.arc ...]");
    static Solver b;
    b.init(argv[1], argv[2], stoi(argv[3]));
    const State root = b.s;
    const int iterations = stoi(argv[5]), bound = b.n + stoi(argv[7]), fuel = stoi(argv[8]);
    string out = argv[4];
    ofstream report(out + ".arc");
    mt19937_64 rng(stoi(argv[6]));
    b.rng.seed(rng());
    for (auto &z : zob)
        z = rng();
    auto rnd = [&](int n) { return int(rng() % n); };
    auto dist = [](int p, int q) { return max(abs(X(p) - X(q)), abs(Y(p) - Y(q))); };
    int initial = b.n, step = 0, queries = 0, ok = 0;
    long long nodes = 0, saved = 0, places = 0;
    vector<Location> spots;
    for (int z = 0; z < M; z++)
        if (root.b[z]) {
            Location r;
            r.site = z;
            r.least = bound + 1;
            spots.push_back(move(r));
        }
    vector<Node> pool;
    unordered_set<uint64_t> seen;
    auto insert = [&](const State &a, int T, int parent) {
        if (!seen.insert(hashstate(a)).second)
            return;
        Node e;
        e.parent = parent;
        e.t = T;
        e.turn = step;

        vector<int> diff;
        for (int z = 0; z < M; z++) {
            if (a.b[z])
                e.cells.push_back(z);
            if (a.b[z] != root.b[z])
                diff.push_back(z);
            if ((parent < 0 ? root.b[z] : b.s.b[z]) != a.b[z])
                e.delta.push_back(z);
        }
        int n = e.n = e.cells.size();
        if (n > bound)
            return;
        int id = pool.size();
        array<uint32_t, M> visits{};
        State current = a;
        for (int h = 0; h < T; h++) {
            int p = current.p;
            visits[p] = visits[p] * 5u + 1 + current.d;
            current.step();
        }
        b.check(current);
        if (n < initial) {
            cout << "hit " << n << " T " << T << " id " << id << " iteration " << step << " parent "
                 << parent << endl;
            string label = out + to_string(n);
            a.save(label + ".in", T);
            ofstream h(label + ".hist");
            for (int j = parent; j >= 0; j = pool[j].parent) {
                auto &p = pool[j];
                h << j << " " << p.t << " " << p.n;
                for (int z : p.cells)
                    h << " " << z;
                h << "\n";
            }
            h.close();
            report.flush();
            exit(0);
        }
        int changes = 0;
        for (auto &loc : spots) {
            int p = loc.site;
            bool removed = !a.b[p];
            if (removed)
                loc.least = min(loc.least, n);
            uint64_t key = 0x517cc1b727220a95ull;
            for (int dy = -3; dy <= 3; dy++)
                for (int dx = -3; dx <= 3; dx++) {
                    int q = p + dx + dy * N;
                    key = (key ^ visits[q] ^ (uint64_t(a.b[q]) << 35)) * 1099511628211ull;
                }
            auto [it, fresh] = loc.slot.emplace(key, loc.entries.size());
            if (fresh) {
                loc.entries.push_back({id, n, 0, step, removed});
                changes++;
                places++;
            } else {
                auto &r = loc.entries[it->second];
                if (n < r.n) {
                    r = {id, n, 0, step, removed};
                    changes++;
                }
            }
        }
        if (!changes && n > initial + 2)
            return;
        if (parent >= 0) {
            report << id << " " << n << " " << T << " " << step << " " << parent << " 0 "
                   << diff.size();
            for (int q : diff)
                report << " " << q;
            report << "\n";
            saved++;
        }
        pool.push_back(move(e));
    };
    insert(root, b.T, -1);
    for (int i = 9; i < argc; i++) {
        ifstream f(argv[i]);
        if (!f)
            throw runtime_error(argv[i]);
        int id, n, t, r, p, k;
        while (f >> id >> n >> t >> r >> p >> k) {
            for (int j = 0, u, v; j < k; j++)
                f >> u >> v;
            int m;
            f >> m;
            State a = root;
            for (int j = 0, q; j < m; j++) {
                f >> q;
                a.b[q] ^= 1;
            }
            if (!f || a.count() != n)
                throw runtime_error("bad input archive");
            insert(a, t, 0);
        }
    }
    auto status = [&]() {
        cout << "iteration " << step << " pool " << pool.size() << " distinct " << places
             << " queries " << queries << " solutions " << ok << " coverage";
        for (int k = initial; k <= bound + 1; k++) {
            int n = 0;
            for (auto &loc : spots)
                n += loc.least == k;
            cout << " " << n;
        }
        cout << " nodes " << nodes << " cpu " << double(clock()) / CLOCKS_PER_SEC << endl;
        report.flush();
    };
    status();
    for (step = 1; step <= iterations; step++) {
        int choice = rnd(spots.size()), grade = INT_MIN, mode = rnd(5);
        for (int i = 0; i < 10; i++) {
            int j = rnd(spots.size());
            auto &l = spots[j];
            int cost = l.least - initial;
            int score = rnd(17) - l.tried / 8;
            if (mode == 0)
                score += min(12, cost * 3);
            else if (mode == 1)
                score += cost == 1 ? 16 : cost == 2 ? 11 : 0;
            else if (mode == 2)
                score += min(int(l.entries.size()) / 4, 12);
            else if (mode == 3 && cost != 0)
                score += 10;
            if (score > grade)
                grade = score, choice = j;
        }
        auto &loc = spots[choice];
        loc.tried++;
        int index = 0;
        grade = INT_MIN;
        bool prefer = loc.least < bound && rnd(2);
        for (int i = 0; i < 21; i++) {
            int j = rnd(loc.entries.size());
            auto &r = loc.entries[j];
            int score = rnd(22) - 7 * (r.n - initial) - min(300, r.visits) * 16;
            if (!r.visits && step - r.birth < 160)
                score += 10;
            if (r.removed == prefer)
                score += 12;
            if (score > grade)
                grade = score, index = j;
        }
        auto &r = loc.entries[index];
        r.visits++;
        int base = r.id, z = loc.site;
        Node e = pool[base];
        State a;
        a.p = root.p;
        a.d = root.d;
        for (int q : e.cells)
            a.b[q] = 1;
        b.reset(a, e.t);
        for (int k = 0; k < 12; k++) {
            int p = z;
            if (!a.b[p] || k >= 7) {
                int grade = INT_MIN;
                for (int q : e.cells) {
                    int d = dist(q, z);
                    if (d > 9 || d == 0)
                        continue;
                    int s = rnd(26) - 2 * d + (root.b[q] ? 0 : 8);
                    if (s > grade)
                        grade = s, p = q;
                }
            }
            if (k >= 10 && !e.delta.empty() && rnd(3))
                p = e.delta[rnd(e.delta.size())];
            int radius = 1 + rnd(4), w = 4 + rnd(6), h = 4 + rnd(6), kind = 0;
            if (rnd(4) == 0)
                kind = rnd(4) + 1, w += 2, h += 2;
            int x = X(p) - w / 2 - 2 + rnd(5), y = Y(p) - h / 2 - 2 + rnd(5);
            b.drop = b.drop2 = b.flip = -1;
            b.pivot = p;
            b.anchor = z;
            b.horizonEnd = b.T;
            b.radius = radius;
            b.radius2 = 1 + rnd(4);
            if (a.b[p] && b.firstRead[p] < b.T && k < 8 && rnd(10) < 8) {
                b.drop = p;
                if (k < 4) {
                    b.flip = p;
                    if (k % 2) {
                        int seen = 0;
                        int span = rnd(3) ? 64 + rnd(450) : b.T;
                        for (int i = x; i < x + w; i++)
                            for (int j = y; j < y + h; j++) {
                                int q = cell(i, j), lag = b.firstRead[p] - b.firstRead[q];
                                if (lag > 0 && lag < span && rnd(++seen) == 0)
                                    b.flip = q;
                            }
                    }
                    if (rnd(2))
                        b.horizonEnd = b.firstRead[p] + 100 + rnd(750);
                }
            }
            b.style = rnd(7);
            b.filter = rnd(3) == 0 ? 10 + rnd(65) : 0;
            b.mask = rng();
            b.extension = rnd(3) ? rnd(3) : 3 + rnd(4);
            b.maxAdds = 2 + rnd(4);
            b.mode = rnd(5) == 0 ? 1 + rnd(5) : 0;
            int maxplus = min(bound - e.n, rnd(10) < 4 ? -1 : rnd(6) == 0 ? 0 : 1 + rnd(3));
            if (e.n >= initial + 3 && rnd(4))
                maxplus = k == 0 ? -2 : -1;
            if (k >= 9 && e.n == initial)
                maxplus = 1 + rnd(3);
            bool good = b.patch({x, y, w, h, kind}, fuel, maxplus);
            queries++;
            nodes += b.nodes;
            if (!good)
                continue;
            ok++;
            for (int j = 0; j < (int)b.accept.size(); j++)
                insert(b.accept[j], b.times[j], base);
        }
        if (step % 200 == 0 || step == iterations)
            status();
    }
}
