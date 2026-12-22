// Finite certificate checks for a one-mark Langton ant.
// See README.md for the two induction arguments.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
void require(bool c, const char *msg) {
    if (!c)
        throw runtime_error(msg);
}
struct P {
    int x, y;
    auto operator<=>(const P &) const = default;
    P operator+(P q) const { return {x + q.x, y + q.y}; }
    P operator-(P q) const { return {x - q.x, y - q.y}; }
    P operator*(int k) const { return {x * k, y * k}; }
};
constexpr P V{-2, -2};
constexpr P step[4] = {{0, 1}, {1, 0}, {0, -1}, {-1, 0}};
using Line = pair<int, int>;
Line line(P p) { return {p.x - p.y, p.x & 1}; }
int level(P p) { return -p.x; }
constexpr int L = 104;
string standard;
// The exact word from Ant.w in Challenge.lean. Black (1) turns left.
constexpr char challenge[] = "LLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRL"
                             "RLLRRLLLLRRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRR";
static_assert(sizeof(challenge) == L + 1);

struct Event {
    P p;
    int heading, color;
};
struct Trace {
    vector<Event> path;
    int onset;
    P drift;
};
constexpr int W = 1024;
int indexOf(P p) {
    require(abs(p.x) < W / 2 && abs(p.y) < W / 2, "outside finite check grid");
    return (p.y + W / 2) * W + (p.x + W / 2);
}
array<unsigned char, W * W> board, parity;
array<int, W * W> touched;
int epoch = 0;
long long total = 0;
vector<P> support;

// Compare the translated state at the start of a candidate block
// with the state at its end on every cell of all later block copies.
bool permanent(const vector<Event> &e, P w) {
    int sx = w.x / 2, sy = w.y / 2;
    auto tag = [&](P p) { return 2 * (sx * p.x - sy * p.y + W) + (p.x & 1); };
    int rear[4 * W]{};
    fill(rear, rear + 4 * W, W);
    for (int t = int(e.size()) - L; t < int(e.size()); t++) {
        P p = e[t].p;
        rear[tag(p)] = min(rear[tag(p)], sx * p.x);
        parity[indexOf(p)] ^= 1;
    }
    bool ok = true;
    for (P p : support) {
        int i = indexOf(p);
        bool before = board[i] ^ parity[i], after = board[i];
        if (before && sx * (p.x + w.x) > rear[tag(p)] && !board[indexOf(p + w)]) {
            ok = false;
            break;
        }
        if (after && sx * p.x > rear[tag(p)]) {
            int j = indexOf(p - w);
            if (!(board[j] ^ parity[j])) {
                ok = false;
                break;
            }
        }
    }
    for (int t = int(e.size()) - L; t < int(e.size()); t++)
        parity[indexOf(e[t].p)] ^= 1;
    return ok;
}
Trace simulate(P z, bool blank = false) {
    ++epoch;
    for (P p : support)
        board[indexOf(p)] = 0;
    support.clear();
    auto mark = [&](P p, int i) {
        if (touched[i] != epoch)
            touched[i] = epoch, support.push_back(p);
    };
    if (!blank) {
        int i = indexOf(z);
        board[i] = 1;
        mark(z, i);
    }
    Trace tr;
    auto &e = tr.path;
    P p{0, 0};
    int d = 0;
    for (int t = 1; t <= 1000000; t++) {
        int i = indexOf(p);
        mark(p, i);
        int c = board[i];
        e.push_back({p, d, c});
        board[i] ^= 1;
        d = (d + 1 + 2 * c) & 3;
        p = p + step[d];
        if (t < 2 * L || t % L || d != e[t - L].heading)
            continue;
        P w = p - e[t - L].p;
        if (abs(w.x) != 2 || abs(w.y) != 2)
            continue;
        bool same = true;
        for (int j = t - L; j < t; j++)
            if (e[j].color != e[j - L].color) {
                same = false;
                break;
            }
        if (!same || !permanent(e, w))
            continue;
        string word;
        for (int j = t - L; j < t; j++)
            word += char('0' + e[j].color);
        if (blank) {
            standard = word;
            // Fix the phase as well as the period. The initial blank
            // block in this certificate begins at phase 88 of Ant.w.
            for (int j = 0; j < L; j++)
                require((word[j] == '1' ? 'L' : 'R') == challenge[(j + 88) % L],
                        "wrong standard phase");
            for (int j = 1; j < L; j++)
                require((word + word).substr(j, L) != word, "nonprimitive word");
        }
        require((standard + standard).find(word) != string::npos, "different highway word");
        tr.onset = t - L;
        tr.drift = w;
        total += t;
        return tr;
    }
    throw runtime_error("no finite witness before the cap");
}

struct Margins {
    map<Line, int> lower, upper;
    void fixed(P p, int pad = 2) {
        auto [it, fresh] = lower.emplace(line(p), level(p) + pad);
        if (!fresh)
            it->second = max(it->second, level(p) + pad);
    }
    void moving(P p) {
        auto [it, fresh] = upper.emplace(line(p), level(p));
        if (!fresh)
            it->second = min(it->second, level(p));
    }
    void tail(P p, P w, bool stay) {
        int diff = w.x - w.y;
        if (!diff) {
            require(stay ? w.x > 0 : w.x < 0, "tail in wrong direction");
            if (stay)
                fixed(p);
            else
                moving(p);
            return;
        }
        // Only lines hit by the opposite side need explicit comparison.
        const auto &other = stay ? upper : lower;
        for (const auto &entry : other) {
            auto [h, b] = entry.first;
            int gap = h - (p.x - p.y);
            if (gap % diff || gap / diff < 0 || b != (p.x & 1))
                continue;
            P q = p + w * (gap / diff);
            if (stay)
                fixed(q);
            else
                moving(q);
        }
    }
    int check() const {
        int smallest = 1000000;
        for (auto [r, a] : lower) {
            auto it = upper.find(r);
            if (it == upper.end())
                continue;
            require(a < it->second, "failed insertion cut");
            smallest = min(smallest, it->second - a);
        }
        return smallest;
    }
};

struct Ray {
    P z;
    int n, h, turn, end;
    P drift;
};
int certify(const Ray &c, int start) {
    int n = c.n;
    require(n >= 1 && c.h == n, "unexpected repeat count");
    P z = c.z + V * n;
    Trace t = simulate(z);
    int k = start + n * L;
    require(t.onset == c.end && t.drift == c.drift, "terminal certificate mismatch");
    bool back = c.turn < t.onset;
    require(k <= c.turn && c.turn <= t.onset, "bad outgoing interval");
    if (back)
        require(c.turn + n * L <= t.onset, "bad returning interval");
    Margins m;
    const auto &e = t.path;
    auto repeated = [&](int lower, P w) {
        for (int j = 0; j < n * L; j++) {
            auto a = e[lower + j % L], b = e[lower + j];
            require(b.p == a.p + w * (j / L) && b.heading == a.heading && b.color == a.color,
                    "unequal copies");
        }
        auto a = e[lower], b = e[lower + n * L];
        require(b.p == a.p + w * n && b.heading == a.heading, "bad block displacement");
        int first = w == V ? lower : lower + (n - 1) * L;
        for (int j = first; j < first + L; j++) {
            m.fixed(e[j].p, 0);
            m.moving(e[j].p + V * n);
        }
    };
    repeated(start, V);
    for (int j = 0; j < start; j++)
        m.fixed(e[j].p);
    for (int j = k; j < c.turn; j++)
        m.moving(e[j].p);
    m.moving(z);
    if (back) {
        repeated(c.turn, V * (-1));
        for (int j = c.turn + n * L; j < t.onset; j++)
            m.fixed(e[j].p);
    }
    for (int j = t.onset; j < t.onset + L; j++)
        m.tail(e[j].p, t.drift, back);
    return m.check();
}
int main(int argc, char **argv) try {
    if (argc != 2) {
        cerr << "Usage: ./check rays.txt\n";
        return 1;
    }
    auto b = simulate({0, 0}, true);
    require(b.drift == V, "wrong blank drift");
    map<Line, P> front, rear;
    set<P> finite;
    for (int i = 0; i < b.onset; i++)
        finite.insert(b.path[i].p);
    for (int i = b.onset; i < b.onset + L; i++) {
        P p = b.path[i].p;
        Line r = line(p);
        if (!front.count(r) || level(front[r]) < level(p))
            front[r] = p;
        if (!rear.count(r) || level(rear[r]) > level(p))
            rear[r] = p;
    }
    cout << "Blank onset " << b.onset << ", period " << L << ", channels " << front.size() << "\n"
         << "Word " << standard << "\n";
    ifstream in(argv[1]);
    require(bool(in), "missing ray data");
    Ray c;
    int rays = 0;
    while (in >> ws && !in.eof()) {
        require(
            bool(in >> c.z.x >> c.z.y >> c.n >> c.h >> c.turn >> c.end >> c.drift.x >> c.drift.y),
            "invalid ray record");
        require(-W < c.z.x && c.z.x < W && -W < c.z.y && c.z.y < W, "ray origin too far away");
        Line r = line(c.z);
        require(front.count(r) && front[r] == c.z, "wrong ray origin");
        front.erase(r);
        rays++;
        require(1 <= c.n && c.n <= 100, "ray depth outside check range");
        for (P p = rear[r]; p != c.z + V * c.n; p = p + V)
            finite.insert(p);
        int gap = certify(c, b.onset);
        cout << "Ray " << rays << " at " << c.z.x << "," << c.z.y << ", repeats " << c.n
             << ", return " << (c.turn < c.end) << ", minimum gap " << gap << "\n";
    }
    require(rays == 22 && front.empty(), "missing ray certificate");
    int worst = 0;
    P point{};
    for (P z : finite) {
        auto t = simulate(z);
        if (t.onset > worst)
            worst = t.onset, point = z;
    }
    cout << "Finite points " << finite.size() << ", maximum onset witness " << worst << " at "
         << point.x << "," << point.y << "\n";
    cout << "All checks passed, " << total << " simulated steps including blank and ray samples.\n";
} catch (const std::exception &e) {
    cerr << "Check failed: " << e.what() << "\n";
    return 1;
}
