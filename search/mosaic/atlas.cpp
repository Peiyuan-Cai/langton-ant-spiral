// Exact donor-strip minimization via ordered boundary crossing traces.
#include "reference.hpp"
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <unordered_map>

namespace {
using Edit = vector<int>;
using Key = uint64_t;
constexpr int L = 256;
// Each integer potential is 1-Lipschitz on lattice edges.
// Its nested sublevel sets determine the slices.
int potential(int axis, int p) {
    int a = x(p), b = y(p);
    switch (axis) {
    case 0:
        return 127 + a;
    case 1:
        return 127 + b;
    case 2:
        return 127 + a + b;
    case 3:
        return 127 + a - b;
    case 4:
        return abs(a) + abs(b);
    case 5:
        return max(abs(a), abs(b));
    case 6:
        return 127 + a + abs(b);
    case 7:
        return 127 + a - abs(b);
    case 8:
        return 127 + b + abs(a);
    case 9:
        return 127 + b - abs(a);
    default: {
        int j = (axis - 10) / 2;
        int cx = 8 * (j % 7 - 3), cy = 8 * (j / 7 - 3);
        return (axis & 1) ? abs(a - cx) + abs(b - cy) : max(abs(a - cx), abs(b - cy));
    }
    }
}
struct Edge {
    int donor, price;
};
struct Vertex {
    int distance = numeric_limits<int>::max();
    int previous = -1, donor = -1;
};
struct Layer {
    unordered_map<Key, int> ids;
    unordered_map<Key, Edge> edges;
    vector<Vertex> states;
    int id(Key h) {
        auto [it, added] = ids.try_emplace(h, (int)ids.size());
        return it->second;
    }
    void add(int left, int right, int price, int donor) {
        Key z = (Key(left) << 32) | unsigned(right);
        auto [it, added] = edges.try_emplace(z, Edge{donor, price});
        if (!added && price < it->second.price)
            it->second = {donor, price};
    }
};
struct Atlas {
    int axis;
    vector<Layer> layers;
    vector<uint8_t> at, level;
    uint64_t states = 0, edges = 0;
    explicit Atlas(int a) : axis(a), layers(L + 1), at(4 * M), level(M) {
        for (int i = -63; i <= 63; i++)
            for (int j = -63; j <= 63; j++) {
                int p = site(i, j), q = potential(axis, p);
                ensure(0 <= q && q < L, "bad level");
                level[p] = q;
                for (int d = 0; d < 4; d++) {
                    int z = potential(axis, p + step[d]);
                    ensure(abs(z - q) <= 1, "potential jump");
                    at[4 * p + d] = q == z ? 0 : max(q, z);
                }
            }
    }
    void add(int id, const vector<int> &path, const vector<int> &dark) {
        Key h[L + 1]{};
        int price[L]{};
        // Hash equality is a relaxation of word equality. A collision can
        // only reduce the minimum, so a negative search result remains valid.
        for (int code : path) {
            unsigned i = at[code];
            h[i] = h[i] * 0x9e3779b185ebca87ULL + unsigned(code + 1);
        }
        h[0] = 0;
        for (int p : dark)
            price[level[p]]++;
        int left = layers[0].id(0);
        for (int i = 0; i < L; i++) {
            int right = layers[i + 1].id(h[i + 1]);
            layers[i].add(left, right, price[i], id);
            left = right;
        }
    }
    pair<int, vector<int>> solve() {
        for (auto &l : layers) {
            l.states.resize(l.ids.size());
            states += l.states.size();
            edges += l.edges.size();
        }
        layers[0].states.at(0).distance = 0;
        for (int i = 0; i < L; i++) {
            for (auto &[code, e] : layers[i].edges) {
                int left = code >> 32, right = uint32_t(code);
                int n = layers[i].states.at(left).distance;
                ensure(n < 1000000, "unreachable left vertex");
                Vertex &dest = layers[i + 1].states.at(right);
                if (n + e.price < dest.distance ||
                    (n + e.price == dest.distance && e.donor < dest.donor))
                    dest = {n + e.price, left, e.donor};
            }
        }
        vector<int> source(L);
        int target = 0;
        for (int i = L; i-- > 0;) {
            auto &v = layers[i + 1].states.at(target);
            source[i] = v.donor;
            target = v.previous;
        }
        return {layers[L].states.at(0).distance, move(source)};
    }
};
struct Donor {
    int t;
    Edit delta;
};
struct Solver {
    Seed base;
    Goal goal;
    int k;
    string out;
    int best;
    vector<Atlas> axes;
    vector<Donor> donors;
    vector<int> required, marks, path, dark;
    set<Edit> unique;
    uint64_t rejected = 0, trimmed = 0;
    bool replay(Grid b, int t) {
        Grid seen{};
        Grid start = b;
        Head h = base.start;
        path.clear();
        for (int i = 0; i < t; i++) {
            int p = h.p;
            if (abs(x(p)) > 62 || abs(y(p)) > 62)
                return false;
            int c = b[p];
            b[p] ^= 1;
            h.move(c);
            seen[p] = 1;
            path.push_back(4 * p + h.d);
        }
        if (!(h == goal.end))
            return false;
        for (int p : required)
            if (goal.color[p] != b[p])
                return false;
        dark.clear();
        for (int p = site(-62, -62); p <= site(62, 62); p++)
            if (start[p] && (seen[p] || goal.required[p]))
                dark.push_back(p);
        return true;
    }
    Grid board(const Edit &d) const {
        Grid b = base.b;
        for (int p : d)
            b[p] ^= 1;
        return b;
    }
    void add(Edit d, int delay) {
        if (unique.count(d))
            return;
        auto b = board(d);
        if (!replay(b, delay)) {
            rejected++;
            return;
        }
        Edit trimmedEdit;
        set_symmetric_difference(marks.begin(), marks.end(), dark.begin(), dark.end(),
                                 back_inserter(trimmedEdit));
        if (trimmedEdit != d)
            trimmed++;
        if (!unique.insert(trimmedEdit).second)
            return;
        int i = donors.size();
        donors.push_back({delay, move(trimmedEdit)});
        for (auto &v : axes)
            v.add(i, path, dark);
        if (donors.size() % 5000 == 0)
            stats();
    }
    void stats() {
        cerr << "donors=" << donors.size() << " rejected=" << rejected << " trimmed=" << trimmed
             << " cpu=" << double(clock()) / CLOCKS_PER_SEC << "\n";
    }
    void read(string file) {
        ifstream f(file);
        ensure(bool(f), "missing donor file");
        string line;
        while (getline(f, line)) {
            vector<int> row;
            int z;
            istringstream r(line);
            while (r >> z)
                row.push_back(z);
            int j = int(row.size()) - 1;
            while (j >= 3 && row[j] > 256)
                j--;
            if (j < 3 || row[j] != int(row.size()) - 1 - j || row[2] < 1 || row[2] > 100000)
                continue;
            Edit d;
            for (j++; j < (int)row.size(); j++) {
                int a = row[j] % 128 - 64, b = row[j] / 128 - 64;
                ensure(abs(a) <= 62 && abs(b) <= 62, "donor bounds");
                d.push_back(site(a, b));
            }
            sort(d.begin(), d.end());
            ensure(adjacent_find(d.begin(), d.end()) == d.end(), "duplicate cell");
            add(move(d), row[2]);
        }
        stats();
    }
    void init(int firstAxis, int count) {
        ensure(firstAxis >= 0 && count >= 1 && firstAxis + count <= 108, "unknown potential");
        best = base.n;
        for (int p = 0; p < M; p++) {
            if (goal.required[p])
                required.push_back(p);
            if (base.b[p])
                marks.push_back(p);
        }
        for (int i = firstAxis; i < firstAxis + count; i++)
            axes.emplace_back(i);
        add({}, base.t);
        ensure(!donors.empty(), "invalid baseline");
    }
    void recover(Atlas &v, int predicted, const vector<int> &source) {
        set<int> involved(source.begin(), source.end());
        map<int, vector<int>> transcript;
        Grid candidate{};
        int duration = 0;
        for (int id : involved) {
            auto &d = donors.at(id);
            ensure(replay(board(d.delta), d.t), "donor changed");
            for (int p : dark)
                if (source[v.level[p]] == id)
                    candidate[p] = 1;
            for (int code : path)
                if (source[v.level[code / 4]] == id)
                    duration++;
            transcript[id] = path;
        }
        for (int j = 1; j < L; j++)
            if (source[j] != source[j - 1]) {
                auto exact = [&](int id) {
                    vector<int> r;
                    for (int code : transcript.at(id))
                        if (v.at[code] == j)
                            r.push_back(code);
                    return r;
                };
                ensure(exact(source[j]) == exact(source[j - 1]),
                       "rolling-key collision on winning path");
            }
        ensure(replay(candidate, duration), "hybrid replay failed");
        ensure(int(dark.size()) == predicted, "cost mismatch");
        string name = out + to_string(predicted);
        ofstream f(name + ".json"), g(name + ".in"), w(name + ".witness");
        f << "{\"black\":[";
        bool comma = false;
        g << duration << " " << x(base.start.p) << " " << y(base.start.p) << " " << base.start.d
          << " " << predicted << "\n";
        for (int p : dark) {
            if (comma)
                f << ",";
            f << "[" << x(p) << "," << y(p) << "]";
            comma = true;
            g << x(p) << " " << y(p) << "\n";
        }
        f << "],\"pos\":[" << x(base.start.p) << "," << y(base.start.p)
          << "],\"heading\":" << base.start.d << ",\"steps\":" << duration << "," << fields(k)
          << "}\n";
        w << "axis " << v.axis << "\n";
        for (int i = 0; i < L; i++)
            if (!i || source[i] != source[i - 1])
                w << "from " << i << " donor " << source[i] << "\n";
        for (int id : involved) {
            auto &d = donors[id];
            w << "donor " << id << " duration " << d.t << " xor";
            for (int p : d.delta)
                w << " " << x(p) << "," << y(p);
            w << "\n";
        }
        f.close();
        g.close();
        w.close();
        ensure(f.good() && g.good() && w.good(), "write failed");
        best = predicted;
        cout << "Improvement " << name << " time " << duration << " via " << involved.size()
             << " donors\n"
             << flush;
    }
    void run() {
        for (auto &v : axes) {
            auto [n, path] = v.solve();
            cout << "axis=" << v.axis << " donors=" << donors.size() << " states=" << v.states
                 << " edges=" << v.edges << " minimum=" << n << "\n"
                 << flush;
            if (n < best)
                recover(v, n, path);
        }
        stats();
    }
};
} // namespace
int main(int argc, char **argv) {
    if (argc < 7) {
        cerr << "usage: atlas reference seed lap prefix firstAxis count [archive...]\n";
        return 2;
    }
    static Solver g;
    g.base = readSeed(argv[2]);
    g.k = stoi(argv[3]);
    g.goal = makeGoal(argv[1], g.k);
    g.out = argv[4];
    g.init(stoi(argv[5]), stoi(argv[6]));
    for (int i = 7; i < argc; i++)
        g.read(argv[i]);
    g.run();
}
