// Population search. See README.md for the reproducible 197-to-173 run.
#include "solver.hpp"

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
