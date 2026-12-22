// Search by changing a few first reads and completing the untouched
// part of the tape optimally at a matching pose on the reference path.
#include "solver.hpp"
using Bits = uint64_t;
const int W = M / 64;
struct BoardBits {
    Bits row[W]{};
    bool at(int p) const { return row[p >> 6] >> (p & 63) & 1; }
    void set(int p) { row[p >> 6] |= 1ULL << (p & 63); }
    void flip(int p) { row[p >> 6] ^= 1ULL << (p & 63); }
    void put(int p, int c) {
        row[p >> 6] = (row[p >> 6] & ~(1ULL << (p & 63))) | Bits(c) << (p & 63);
    }
    int count() const {
        int n = 0;
        for (auto x : row)
            n += __builtin_popcountll(x);
        return n;
    }
};
int env(const char *key, int v) {
    return getenv(key) ? stoi(getenv(key)) : v;
}
struct Project : Solver {
    struct Tape {
        BoardBits required, black;
    };
    vector<Tape> target;
    BoardBits touched, active, initial;
    int expense = 0;
    vector<int> occ[4 * M][2], checks[4 * M];
    struct Update {
        int p;
        bool fresh;
    };
    Update log[64000];
    int used = 0, beg = 0, upper = 0, p0 = 0;
    int horizon, skip, radius, forks, delay, slack, stride, gain = 0;
    int early = env("EARLY", 0), late = env("LATE", 1000000), longer = env("LONG", 0),
        rankMin = env("RANK", 0);
    int prevent = env("PREVENT", 0), hard = env("HARD", 0), anchor = env("ANCHOR", 0);
    long long maxTime = env("TIMELIMIT", 0);
    int currentBest, totalWins = 0, tag = 0, arm[10], when[10];
    long long visited = 0, probes = 0, full = 0, possible = 0, newRows = 0, checkBits = 0;
    unordered_set<uint64_t> signatures;
    uint64_t seedHash[M];
    string prefix;
    ofstream archive;
    int histo[64]{};
    // Compute all required colours by scanning backward from the comparison.
    void prepare() {
        currentBest = n;
        State a = s;
        vector<int> colors;
        for (int i = 0; i < T; i++) {
            colors.push_back(a.b[a.p]);
            a.step();
        }
        target.resize(T + 1);
        for (int p = 0; p < M; p++) {
            seedHash[p] = rng();
            if (s.b[p])
                active.set(p);
            if (care[p]) {
                target[T].required.set(p);
                if (ref.b[p])
                    target[T].black.set(p);
            }
        }
        for (int t = T; t-- > 0;) {
            int p = path[t].p;
            target[t] = target[t + 1];
            target[t].required.set(p);
            target[t].black.put(p, colors[t]);
        }
        for (int i = 0; i <= T; i++) {
            auto [p, d] = path[i];
            int z = p * 4 + d;
            if (i == T || i % stride == 0)
                checks[z].push_back(i);
            else
                occ[z][colors[i]].push_back(i);
        }
        uint64_t code = 0;
        for (int z = 0; z < M; z++)
            if (s.b[z])
                code ^= seedHash[z];
        signatures.insert(code);
        archive.open(prefix + ".arc", ios::out);
        if (!archive)
            throw runtime_error("cannot create archive");
    }
    void store(const BoardBits &bits, int j, int depth, int count) {
        possible++;
        uint64_t code = 0;
        for (int k = 0; k < W; k++)
            for (auto x = bits.row[k]; x; x &= x - 1)
                code ^= seedHash[k * 64 + __builtin_ctzll(x)];
        if (!signatures.emplace(code).second)
            return;
        int t = T + beg + used - j;
        if (t <= 0 || t >= 200000)
            return;
        State next = s;
        vector<int> diff;
        int r = 0;
        for (int p = 0; p < M; p++) {
            if (s.b[p] != bits.at(p)) {
                next.b[p] ^= 1;
                diff.push_back(p);
                r = max(r, max(abs(X(p) - X(p0)), abs(Y(p) - Y(p0))));
            }
        }
        if (next.count() != count)
            throw runtime_error("wrong projection count");
        int mass = abs(t - T) + 4 * int(diff.size()) + r;
        if (count > currentBest && mass < rankMin)
            return;
        State final = next;
        for (int u = 0; u < t; u++) {
            if (final.p < N || final.p >= M - N || abs(X(final.p)) >= 62)
                throw runtime_error("projection outside");
            final.step();
        }
        check(final);
        ++newRows;
        histo[clamp(count - n + 16, 0, 63)]++;
        archive << newRows << " " << count << " " << t << " " << beg << " " << j << " " << depth;
        for (int d = 0; d < depth; d++)
            archive << " " << arm[d] << " " << when[d];
        archive << " " << diff.size();
        for (int z : diff)
            archive << " " << z;
        archive << '\n';
        if (count < currentBest) {
            currentBest = count;
            totalWins++;
            archive.flush();
            string name = prefix + to_string(count);
            next.save(name + ".in", t);
            ofstream h(name + ".hist");
            h << 0 << " " << T << " " << n;
            for (int p = 0; p < M; p++)
                if (s.b[p])
                    h << " " << p;
            h << "\n";
            cerr << "hit " << count << " t " << t << " row " << newRows << " i=" << beg
                 << " j=" << j << " depth=" << depth << " edits=" << diff.size()
                 << " cpu=" << clock() * 1e-6 << endl;
        }
    }
    // At a common pose, check every site already read, then fill only
    // the as-yet unread marks needed by the retained suffix.
    inline void offer(int j, int p, int depth) {
        probes++;
        const auto &v = target[j];
        auto mismatch = [&](int k) {
            return touched.row[k] & ((active.row[k] & v.required.row[k]) ^ v.black.row[k]);
        };
        if (mismatch(p >> 6) || mismatch(p0 >> 6))
            return;
        for (int d = 1; d < depth; d++)
            if (mismatch(arm[d] >> 6))
                return;
        full++;
        int x0 = p >> 6;
        for (int off = 0; off < W; off++) {
            int k = (x0 + ((off & 1) ? -((off + 1) >> 1) : off >> 1)) & (W - 1);
            if (mismatch(k))
                return;
        }
        int c = expense;
        BoardBits answer;
        for (int k = 0; k < W; k++) {
            auto need = v.black.row[k] & ~touched.row[k];
            answer.row[k] = need | initial.row[k];
            c += __builtin_popcountll(need);
            if (c > n + slack)
                return;
        }
        store(answer, j, depth, c);
    }
    inline void join(int p, int d, int depth) {
        int z = p * 4 + d;
        for (int j : checks[z])
            if (j > beg && j <= upper)
                offer(j, p, depth);
        if (!touched.at(p)) {
            for (int j : occ[z][1 - active.at(p)])
                if (j > beg && j <= upper)
                    offer(j, p, depth);
        }
    }
    inline void append(int &p, int &d, bool fresh) {
        int c = active.at(p);
        if (fresh) {
            touched.set(p);
            initial.put(p, c);
            expense += c;
        }
        log[used++] = {p, fresh};
        active.flip(p);
        d = (d + 1 + 2 * c) & 3;
        p += delta[d];
    }
    // Each recursive call changes a single first visit. Repeated visits
    // alternate deterministically and are undone on return.
    void wander(int p, int d, int depth) {
        int mark = used, start = p;
        assert(!touched.at(p));
        arm[depth - 1] = p;
        when[depth - 1] = used;
        active.flip(p);
        append(p, d, true);
        int stop = horizon + (depth == 1 ? longer : 0);
        while (used <= stop && p >= 3 * N && p < M - 3 * N && abs(X(p)) <= 59) {
            visited++;
            join(p, d, depth);
            bool fresh = !touched.at(p);
            if (fresh && depth < forks && used <= delay &&
                max(abs(X(p) - X(p0)), abs(Y(p) - Y(p0))) <= radius &&
                (!prevent || active.at(p) || depth < 2 || expense < n) &&
                (!hard || active.at(p) || s.b[p0])) {
                wander(p, d, depth + 1);
            }
            append(p, d, fresh);
        }
        while (used > mark) {
            auto [q, fresh] = log[--used];
            active.flip(q);
            if (fresh) {
                touched.flip(q);
                expense -= active.at(q);
                initial.put(q, 0);
            }
        }
        active.flip(start);
    }
    void execute() {
        for (int i = 0; i < T; i++) {
            auto [p, d] = path[i];
            bool fresh = !touched.at(p);
            if (fresh && i >= early && i <= late && (!anchor || s.b[p])) {
                beg = i;
                upper = min(T, i + skip);
                p0 = p;
                wander(p, d, 1);
                if (maxTime && clock() > 1000000 * maxTime)
                    break;
            }
            append(p, d, fresh);
            used = 0;
            if ((i + 1) % 5000 == 0)
                report(i + 1);
        }
        report(T);
        for (int i = 0; i < 64; i++)
            if (histo[i])
                cerr << i - 16 << ":" << histo[i] << " ";
        cerr << endl;
    }
    void report(int t) {
        archive.flush();
        cerr << "step " << t << " visits=" << visited << " tests=" << probes << " full=" << full
             << " solutions=" << possible << " unique=" << newRows << " best=" << currentBest
             << " cpu=" << clock() * 1e-6 << endl;
    }
};
int main(int argc, char **argv) {
    if (argc != 12) {
        cerr << "usage: project 741.in seed.in 3 output_prefix depth radius delay horizon max_skip "
                "stride slack\n";
        return 1;
    }
    static Project q;
    q.init(argv[1], argv[2], stoi(argv[3]));
    q.rng.seed(42);
    q.prefix = argv[4];
    q.forks = stoi(argv[5]);
    q.radius = stoi(argv[6]);
    q.delay = stoi(argv[7]);
    q.horizon = stoi(argv[8]);
    q.skip = stoi(argv[9]);
    q.stride = stoi(argv[10]);
    q.slack = stoi(argv[11]);
    if (q.stride < 1 || q.forks < 1 || q.forks > 10 || q.horizon < 0 || q.horizon > 59000 ||
        q.radius < 0 || q.delay < 0 || q.skip < 0 || q.skip > 200000 || q.slack < 0 ||
        q.slack > M || q.longer < 0 || q.longer > 59000 || q.horizon + q.longer >= 60000)
        throw runtime_error("invalid projection parameters");
    q.prepare();
    q.execute();
}
