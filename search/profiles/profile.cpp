#include "patch.hpp"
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
            "profile reference-or-goal start.in k out iterations seed slack fuel [warm.arc ...]");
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
    for (int i = 9; i < argc; i++)
        loadBank(argv[i], root, insert);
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
