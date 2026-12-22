#pragma once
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
        if (p < N || p >= M - N || abs(X(p)) >= 63)
            throw runtime_error("path outside buffer");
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
    Visit entry;
    vector<Visit> starts;
    int triedPoses;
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
        if (k >= 1000) {
            s.read(fn, T);
            ifstream f(reference);
            int x, y, m, w;
            if (!(f >> x >> y >> ref.d >> m) || abs(x) > 60 || abs(y) > 60 || m < 0 || m > M ||
                ref.d < 0 || ref.d > 3)
                throw runtime_error("missing target");
            ref.p = cell(x, y);
            for (int i = 0; i < m; i++) {
                if (!(f >> x >> y >> w) || x < -64 || x >= 64 || y < -64 || y >= 64 || w < 0 ||
                    w > 1)
                    throw runtime_error("invalid target");
                int p = cell(x, y);
                if (care[p])
                    throw runtime_error("repeated site");
                care[p] = 1;
                ref.b[p] = w;
            }
            reset(s, T);
            return;
        }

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
        a.p = entry.p;
        a.d = entry.d;
        for (int p : sites)
            a.b[p] = cur[p] == 2 ? (care[p] ? ref.b[p] : 0) : initial[p];
        for (int p : forced)
            a.b[p] ^= 1;
        if ((a.b == s.b && a.p == s.p && a.d == s.d) ||
            T + top - totalInside - outsideTime >= 200000)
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
        triedPoses = 0;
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
        if (starts.empty()) {
            // The regular profile search keeps the original pose.
            entry = {s.p, s.d};
            go(portals[0].enter.p, portals[0].enter.d, 0, 0);
        } else {
            if (beginAt != 0 || !inside[s.p])
                throw runtime_error("a variable pose requires complete replacement of the prefix");
            for (auto e : starts)
                if (inside[e.p]) {
                    entry = e;
                    triedPoses++;
                    budget = nodes + fuel;
                    go(entry.p, entry.d, 0, 0);
                    if (!accept.empty() && best < cost)
                        break;
                }
        }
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

// All archived masks are relative to the supplied starting board.
template <class Accept> void loadBank(const string &name, const State &root, Accept accept) {
    ifstream in(name);
    if (!in)
        throw runtime_error("cannot read " + name);
    int id, n, t, iteration, parent, k;
    while (in >> id) {
        if (!(in >> n >> t >> iteration >> parent >> k) || t <= 0 || t >= 200000 || k < 0 || k > M)
            throw runtime_error("bad archive header");
        for (int i = 0, x, y; i < k; ++i)
            if (!(in >> x >> y))
                throw runtime_error("truncated metadata");
        int m;
        if (!(in >> m) || m < 0 || m > M)
            throw runtime_error("bad archive count");
        State a = root;
        for (int i = 0, z; i < m; ++i) {
            if (!(in >> z) || z < 0 || z >= M)
                throw runtime_error("invalid archive cell");
            a.b[z] ^= 1;
        }
        if (a.count() != n)
            throw runtime_error("population mismatch");
        accept(a, t, 0);
    }
    if (!in.eof())
        throw runtime_error("trailing data");
}
