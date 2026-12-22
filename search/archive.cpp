// Prioritize rare changes in a pool initialized by one or more projection runs.
#include "solver.hpp"

struct Node {
    vector<int> cells, last;
    int T, parent, tried = 0, weight = 0, birth = 0;
    vector<int> support;
};
int main(int argc, char **argv) {
    static Solver b;
    if (argc < 9) {
        cerr << "usage: archive 741.in seed.in k output_prefix iterations rng_seed slack "
                "node_budget [arc_file ...]\n";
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
    int best = b.n, root = 0;
    bool improve = false;
    vector<Node> pool;
    unordered_set<uint64_t> seen;
    map<int, vector<int>> bucket;
    int rounds = 0;
    int chosen[M]{};
    const State baseline = b.s;
    auto distance = [](int p, int q) { return max(abs(X(p) - X(q)), abs(Y(p) - Y(q))); };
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
        e.birth = rounds;
        if (parent >= 0) {
            int span = abs(t - pool[parent].T);
            e.weight = min(span / 24, 10) + min(int(e.last.size()), 5);
            if (span > 500)
                e.weight += 2;
            e.support = e.last;
            for (int k : pool[parent].support) {
                if (e.support.size() >= 18)
                    break;
                if (find(e.support.begin(), e.support.end(), k) != e.support.end())
                    continue;
                bool near = false;
                for (int p : e.last)
                    if (distance(p, k) <= 9)
                        near = true;
                if (near)
                    e.support.push_back(k);
            }
        }
        if (v < best) {
            improve = true;
            best = v;
            root = id;
            bucket.clear();
            fill(chosen, chosen + M, 0);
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
    for (int arg = 9; arg < argc; arg++) {
        ifstream f(argv[arg]);
        if (!f)
            throw runtime_error(argv[arg]);
        int id, n, t, i, j, d;
        while (f >> ws && f.peek() != char_traits<char>::eof()) {
            if (!(f >> id >> n >> t >> i >> j >> d) || n < 1 || n > M || d < 0 || d > 10 ||
                t <= 0 || t >= 200000)
                throw runtime_error("invalid archive header");
            int p, w;
            for (int k = 0; k < d; k++)
                if (!(f >> p >> w) || p < 0 || p >= M)
                    throw runtime_error("invalid perturbation");
            if (!(f >> w) || w < 0 || w > M)
                throw runtime_error("invalid edit count");
            State a = baseline;
            bool any = false, near = false;
            for (int k = 0; k < w; k++) {
                if (!(f >> p) || p < 0 || p >= M || abs(X(p)) > 60 || abs(Y(p)) > 60)
                    throw runtime_error("invalid edit");
                if (a.b[p])
                    any = true;
                a.b[p] ^= 1;
                for (int z : pool[0].cells)
                    if (distance(p, z) <= 5) {
                        near = true;
                        break;
                    }
            }
            if (!f || a.count() != n)
                throw runtime_error("bad archive");
            if (n > best + max_extra)
                continue;
            if (n > best + 1 && (!near || (!any && abs(t - b.T) < 96)))
                continue;
            // Treat every incoming proposal as untrusted. Replay it before insertion.
            State final = a;
            for (int r = 0; r < t; r++) {
                if (final.p < N || final.p >= M - N || abs(X(final.p)) >= 62)
                    throw runtime_error("archive bounds");
                final.step();
            }
            b.check(final);
            insert(a, t, 0);
        }
        cout << "imported " << argv[arg] << " total " << pool.size() << endl;
    }
    long long nodes = 0;
    int num = 0, sol = 0;
    for (int t = 0; t < reps; t++) {
        rounds = t;
        int base = root;
        if (ri(20)) {
            int r = ri(100);
            int n = min(max_extra, (r < 15   ? 0
                                    : r < 45 ? 1
                                    : r < 70 ? 2
                                    : r < 85 ? 3
                                    : r < 96 ? 4
                                             : 5));
            while (n && !bucket[best + n].size())
                n--;
            auto &cand = bucket[best + n];
            if (!cand.size())
                continue;
            bool novelty = ri(4) > 0;
            int top = INT_MIN;
            for (int k = 0; k < 12; k++) {
                int c = cand[ri(cand.size())];
                auto &e = pool[c];
                int rare = 32;
                for (int q : e.last)
                    rare = min(rare, chosen[q]);
                int score = int(ri(11)) - min(300, e.tried) * 14;
                if (novelty)
                    score += e.weight - rare;
                if (!e.tried && e.birth > 0 && rounds - e.birth < 250)
                    score += 8;
                if (score > top) {
                    top = score;
                    base = c;
                }
            }
        }
        pool[base].tried++;
        for (int z : pool[base].last)
            chosen[z]++;
        auto cells = pool[base].cells;
        auto last = pool[base].last;
        auto support = pool[base].support;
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
            if (!last.empty() && base != root) {
                if (ri(4) || support.empty())
                    p = last[ri(last.size())];
                else
                    p = support[ri(support.size())];
            }
            b.pivot = p;
            int x = X(p) - w / 2 - 2 + int(ri(5)), y = Y(p) - h / 2 - 2 + int(ri(5));
            if (ri(3) == 0) {
                vector<int> others;
                for (int z : cells)
                    if (distance(p, z) <= 9 && p != z)
                        others.push_back(z);
                if (!others.empty()) {
                    int q = others[ri(others.size())];
                    int dx = abs(X(p) - X(q)), dy = abs(Y(p) - Y(q));
                    w = max(5, dx + 2 + int(ri(5)));
                    h = max(5, dy + 2 + int(ri(5)));
                    x = min(X(p), X(q)) - int(ri(w - dx));
                    y = min(Y(p), Y(q)) - int(ri(h - dy));
                    kind = ri(2) ? 0 : 3 + ((X(p) - X(q)) * (Y(p) - Y(q)) > 0);
                    if (w * h > 90)
                        b.filter = 25 + ri(50);
                    if (ri(2)) {
                        b.style = 6;
                        b.pivot = q;
                    }
                }
            }
            int maxplus = min(max_extra + best - b.n,
                              ri(10) < 5 ? -1 : (ri(3) == 0 ? 0 : 1 + int(ri(3) == 0)));
            if (b.n > best && (rep < 3 || b.n >= best + 3))
                maxplus = rep < 2 ? max(-2, best - b.n) : -1;
            if (rep >= 14 && b.n >= best + 3)
                maxplus = 0;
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
                    if (r > 5 && b.accept[j].count() >= b.n)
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
