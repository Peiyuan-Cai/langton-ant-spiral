#include "patch.hpp"
// The minimum number of marks required at a cut is computed in linear
// time. A mark which has already had its last read and is absent from the
// protected mask can be erased. Starting later can also remove an initial
// black turn or a short prefix which consumed several black turns.
struct Record {
    State a;
    int t, n, parent, tries, cut;
};
int main(int argc, char **argv) {
    if (argc < 8)
        throw runtime_error("launch target.goal base.in out steps seed fuel slack [warm.arc ...]");
    static Solver b;
    b.init(argv[1], argv[2], 1101);
    const State root = b.s;
    if (b.T == 0)
        throw runtime_error("expected a nonempty prefix");
    const int initial = b.n, steps = stoi(argv[4]), fuel = stoi(argv[6]), slack = stoi(argv[7]);
    string out = argv[3];
    mt19937_64 random(stoull(argv[5]));
    b.rng.seed(random());
    auto rnd = [&](int m) { return int(random() % m); };
    for (auto &u : zob)
        u = random();
    static uint64_t pose[4 * M];
    for (auto &u : pose)
        u = random();
    unordered_set<uint64_t> seen, active;
    deque<Record> pool;
    ofstream bank(out + ".poses");
    int step = 0, queries = 0, delayed = 0, freePose = 0;
    long long nodes = 0, launched = 0;
    auto add = [&](const State &a, int t, int parent) {
        uint64_t key = hashstate(a) ^ pose[4 * a.p + a.d];
        if (!seen.insert(key).second)
            return;
        int last[M];
        fill(last, last + M, -1);
        State w = a;
        for (int h = 0; h < t; h++) {
            if (abs(X(w.p)) >= 62 || abs(Y(w.p)) >= 62)
                throw runtime_error("temporary board outside arena");
            last[w.p] = h;
            w.step();
        }
        b.check(w);
        w = a;
        for (int z = 0; z < M; z++)
            if (last[z] < 0 && !b.care[z])
                w.b[z] = 0;
        State best = w;
        int price = w.count(), least = price, cut = 0;
        for (int h = 0; h < t; h++) {
            int q = w.p;
            price -= w.b[q];
            w.step();
            if (last[q] == h && !b.care[q])
                w.b[q] = 0;
            price += w.b[q];
            if (price < least) {
                least = price;
                cut = h + 1;
                best = w;
            }
        }
        if (least > initial + slack)
            return;
        if (!active.insert(hashstate(best) ^ pose[4 * best.p + best.d]).second)
            return;
        if (cut > 0)
            delayed++;
        if (best.p != root.p || best.d != root.d)
            freePose++;
        int id = pool.size();
        bank << id << " " << parent << " " << step << " " << cut << " " << t - cut << " " << least
             << " " << X(best.p) << " " << Y(best.p) << " " << best.d;
        for (int z = 0; z < M; z++)
            if (best.b[z] != root.b[z])
                bank << " " << z;
        bank << "\n";
        if (least < initial) {
            string tag = out + to_string(least);
            best.save(tag + ".in", t - cut);
            cout << "hit " << least << " T " << t - cut << " pose " << X(best.p) << " " << Y(best.p)
                 << " " << best.d << " iteration " << step << " parent " << parent << " cut " << cut
                 << endl;
            ofstream path(tag + ".path");
            for (int k = parent; k >= 0; k = pool[k].parent) {
                auto &r = pool[k];
                path << k << " " << r.t << " " << X(r.a.p) << " " << Y(r.a.p) << " " << r.a.d << " "
                     << r.n;
                for (int z = 0; z < M; z++)
                    if (r.a.b[z])
                        path << " " << z;
                path << "\n";
            }
            path.close();
            bank.close();
            exit(0);
        }
        if (t > cut && pool.size() < 18000)
            pool.push_back({best, t - cut, least, parent, 0, cut});
    };
    add(root, b.T, -1);
    for (int f = 8; f < argc; ++f)
        loadBank(argv[f], root, add);
    auto status = [&] {
        cout << "iteration " << step << " pool " << pool.size() << " moved " << freePose << " cut "
             << delayed << " queries " << queries << " poses " << launched << " nodes " << nodes
             << " cpu " << double(clock()) / CLOCKS_PER_SEC << endl;
        bank.flush();
    };
    status();
    for (step = 1; step <= steps; step++) {
        int base = 0, score = INT_MIN;
        for (int i = 0; i < 15; i++) {
            int id = rnd(pool.size());
            auto &e = pool[id];
            int quality = rnd(24) - 12 * (e.n - initial) - 5 * e.tries;
            if (e.a.p != root.p || e.a.d != root.d)
                quality += 10;
            if (quality > score) {
                score = quality;
                base = id;
            }
        }
        if (!rnd(12))
            base = 0;
        auto &R = pool[base];
        R.tries++;
        b.reset(R.a, R.t);
        int start = R.a.p;
        vector<int> nearby;
        for (int z = 0; z < M; z++)
            if (R.a.b[z] && max(abs(X(z) - X(start)), abs(Y(z) - Y(start))) <= 9)
                nearby.push_back(z);
        for (int q = 0; q < 5; q++) {
            int w = 4 + rnd(7), h = 4 + rnd(7);
            int x = X(start) - rnd(w), y = Y(start) - rnd(h);
            b.extension = rnd(4) ? rnd(3) : 3 + rnd(3);
            b.anchor = b.pivot = start;
            b.drop = b.drop2 = b.flip = -1;
            b.horizonEnd = rnd(3) ? b.T : 100 + rnd(350);
            b.radius = 2 + rnd(5);
            b.radius2 = 1 + rnd(4);
            if (!nearby.empty()) {
                int j = -1, seenmarks = 0;
                for (int z : nearby) {
                    if (X(z) < x || X(z) >= x + w || Y(z) < y || Y(z) >= y + h)
                        continue;
                    if (!rnd(++seenmarks))
                        j = z;
                }
                if (j >= 0) {
                    b.pivot = j;
                    if (rnd(4) == 0)
                        b.drop = j;
                }
            }
            b.mask = random();
            b.style = rnd(7);
            b.maxAdds = 1 + rnd(4);
            b.mode = rnd(5) == 0 ? 1 + rnd(5) : 0;
            b.filter = rnd(3) == 0 ? 15 + rnd(45) : 0;
            int maxplus = rnd(6) < 3 ? initial - R.n - 1 : rnd(2) ? 0 : 1 + rnd(2);
            if (q == 4)
                maxplus = 1 + rnd(2);
            b.starts.clear();
            int count = 5 + rnd(7);
            for (int j = 0; j < count; j++) {
                int p;
                if (j < 2)
                    p = b.path[rnd(min(72, b.T))].p;
                else if (j < 4)
                    p = start + delta[rnd(4)] * (1 + rnd(3));
                else
                    p = cell(x + rnd(w), y + rnd(h));
                int d = (X(p) + Y(p)) & 1;
                d += 2 * rnd(2);
                if (p == start && d == R.a.d && j != 0)
                    d ^= 2;
                b.starts.push_back({p, d});
            }
            if (!rnd(4))
                b.starts.push_back({start, R.a.d});
            int kind = rnd(4) ? 0 : rnd(3);
            bool ok = b.patch({x, y, w, h, kind}, fuel, maxplus);
            queries++;
            launched += b.triedPoses;
            nodes += b.nodes;
            if (ok)
                for (int j = 0; j < (int)b.accept.size(); j++)
                    add(b.accept[j], b.times[j], base);
        }
        if (step % 100 == 0 || step == steps)
            status();
    }
}
