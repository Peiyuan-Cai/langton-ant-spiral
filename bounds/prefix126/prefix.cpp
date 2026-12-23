// Unrestricted-pose prefix replacement for the 126-cell trajectory.
// One source file. See README.md for the exact scope and the late-cut bound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace {
using namespace std;
constexpr int W = 512, M = W * W, O = (W / 2) * (W + 1);
constexpr int step[4] = {W, 1, -W, -1};
constexpr int unknown = 2;
int x(int p) { return p % W - W / 2; }
int y(int p) { return p / W - W / 2; }
int site(int x, int y) { return O + x + y * W; }
int radius(int p) { return max(abs(x(p)), abs(y(p))); }
void check(bool test, const char *message) {
    if (!test)
        throw runtime_error(message);
}
using Grid = array<uint8_t, M>;
struct Pose {
    int p, d;
    void advance(int bit) {
        d = (d + 1 + 2 * bit) % 4;
        p += step[d];
    }
    bool operator==(const Pose &) const = default;
};
struct Visit {
    Pose head;
    int before;
};
int shrink(int z) { return z < 0 ? z + 2 : z - 2; }
struct Search {
    Grid req, initial, target;
    Pose initialPose, checkpoint{site(-12, 40), 0};
    vector<Visit> path;
    int initialCount = 0, depth = 0, T = 0, cut = 0, extraLap = 0;
    string output;
    long long branches = 0, nodes = 0, pruned = 0;
    int starts = 0, eligible = 0, maxCut = 0, minimum = 1000000;

    void goal(const string &name) {
        Grid reference{}, footprint{};
        ifstream f(name);
        string row;
        int count = 0;
        for (int i = 0; i < 86; i++) {
            check(bool(f >> row) && row.size() == 78, "invalid reference row");
            for (int j = 0; j < 78; j++) {
                check(row[j] == 'X' || row[j] == '.', "invalid reference character");
                int c = row[j] == 'X';
                reference[site(j - 38, 46 - i)] = c;
                count += c;
            }
        }
        check(count == 741 && !(f >> row), "reference size");
        Grid board = reference;
        Pose a{site(-8, 40), 0};
        for (int j = 0; j < 2488; j++) {
            check(radius(a.p) >= 23 && radius(a.p) < 80, "unexpected reference footprint");
            int p = a.p;
            footprint[p] = 1;
            a.advance(board[p]);
            board[p] ^= 1;
        }
        check(a == Pose{site(-10, 42), 0}, "reference checkpoint");
        if (extraLap)
            checkpoint = {site(-14, 42), 0};
        req.fill(unknown);
        for (int p = 0; p < M; p++) {
            int u = shrink(shrink(x(p))), v = y(p);
            if (extraLap) {
                u = shrink(u);
                v = shrink(v);
            }
            int color = reference[site(u, v)];
            while (u < -2 || u > 1 || v < -2 || v > 1) {
                if (footprint[site(u, v)]) {
                    req[p] = color;
                    break;
                }
                u = shrink(u);
                v = shrink(v);
            }
        }
    }
    int price() const { return count(req.begin(), req.end(), 1); }
    void seed(const string &name) {
        ifstream f(name);
        int a, b, d;
        check(bool(f >> T >> a >> b >> d >> initialCount), "invalid input");
        check(T > 0 && T < 1000000 && abs(a) <= 64 && abs(b) <= 64 && d >= 0 && d <= 3,
              "bad seed pose");
        check(initialCount >= 1 && initialCount <= 1000, "bad population");
        initialPose = {site(a, b), d};
        initial.fill(0);
        for (int j = 0; j < initialCount; j++) {
            check(bool(f >> a >> b) && abs(a) <= 64 && abs(b) <= 64, "bad cell");
            int p = site(a, b);
            check(!initial[p], "duplicate cell");
            initial[p] = 1;
        }
        string extra;
        check(!(f >> extra), "unexpected fields");
        Pose q = initialPose;
        Grid board = initial;
        for (int j = 0; j < T; j++) {
            check(radius(q.p) <= 64, "old trajectory left allowed box");
            int p = q.p;
            path.push_back({q, board[p]});
            q.advance(board[p]);
            board[p] ^= 1;
        }
        check(q == checkpoint, "checkpoint pose mismatch");
        for (int z = 0; z < M; z++)
            check(req[z] == unknown || req[z] == board[z], "checkpoint color mismatch");
    }
    [[noreturn]] void witness(Pose head, int cost, int length) {
        Grid b{};
        for (int p = 0; p < M; p++)
            b[p] = req[p] == 1;
        check(count(b.begin(), b.end(), 1) == cost, "miscounted witness");
        int t = length + T - cut;
        ofstream out(output);
        check(bool(out), "could not open witness");
        out << t << " " << x(head.p) << " " << y(head.p) << " " << head.d << " " << cost << "\n";
        for (int p = 0; p < M; p++)
            if (b[p])
                out << x(p) << " " << y(p) << "\n";
        out.close();
        Pose q = head;
        for (int i = 0; i < t; i++) {
            if (i >= length) {
                auto v = path[cut + i - length];
                check(q == v.head && b[q.p] == v.before, "witness changed the fixed suffix");
            }
            int p = q.p;
            q.advance(b[p]);
            b[p] ^= 1;
        }
        check(q == checkpoint, "witness endpoint mismatch");
        // The goal is reconstructed from the input reference before replay.
        for (int p = 0; p < M; p++)
            check(target[p] == unknown || target[p] == b[p], "witness misses goal");
        cout << "IMPROVEMENT cost " << cost << " old_cut " << cut << " new_length " << length
             << " start " << x(head.p) << " " << y(head.p) << " " << head.d << "\n";
        exit(0);
    }
    // If the already fixed turns in reverse order end with a segment
    // scoring w = rights - 3*lefts, the unresolved earlier part has at
    // most 6-w available under the universal turn bound.
    static int gain(int n, int w = 0) { return min(n, (n + 6 - w) / 2); }
    int nextWeight(int w, int before) const { return before ? max(0, w - 3) : w + 1; }
    void back(Pose h, int n, int rest, int weight) {
        nodes++;
        if (n < initialCount)
            witness(h, n, depth - rest);
        if (n - gain(rest, weight) >= initialCount) {
            pruned++;
            return;
        }
        int p = h.p - step[h.d];
        int post = req[p];
        if (post == unknown) {
            branches++;
            req[p] = 0;
            back({p, (h.d + 3) & 3}, n, rest - 1, nextWeight(weight, 0));
            req[p] = 1;
            back({p, (h.d + 1) & 3}, n + 1, rest - 1, nextWeight(weight, 1));
        } else {
            req[p] = 1 - post;
            back({p, (h.d + 1 + 2 * post) & 3}, n + 1 - 2 * post, rest - 1,
                 nextWeight(weight, 1 - post));
        }
        req[p] = post;
    }
    void run() {
        // RectXYEdge.startup_sharp at (10,8), or (11,9) for the control.
        check(depth >= 0 && depth <= 320, "depth beyond certified work area");
        check(2 * (initialCount - 1) + depth < 1526 + 64 * extraLap, "late joins not excluded");
        int n = price();
        target = req;
        for (cut = T; cut > 0; --cut) {
            auto v = path[cut - 1];
            int p = v.head.p, c = v.before;
            Pose h = v.head;
            h.advance(c);
            if (n < initialCount)
                witness(h, n, 0);
            if (n - gain(depth) < initialCount) {
                eligible++;
                maxCut = max(maxCut, cut);
            }
            minimum = min(minimum, n);
            check(req[p] == unknown || req[p] == 1 - c, "suffix inconsistency");
            if (depth && req[p] == unknown && n + (1 - c) - gain(depth - 1) < initialCount) {
                // First mismatch in reverse. The previous site is forced,
                // and the turn there must be the opposite of the old turn.
                starts++;
                req[p] = 1 - c;
                back({p, v.head.d ^ 2}, n + 1 - c, depth - 1, nextWeight(0, 1 - c));
                req[p] = unknown;
            }
            n += c - (req[p] == 1);
            req[p] = c;
        }
        // With no old prefix left, the new ant may have taken extra steps.
        back(initialPose, n, depth, 0);
        cout << "NO IMPROVEMENT depth " << depth << " minimum_at_positive_cut " << minimum
             << " eligible_cuts " << eligible << " last_eligible " << maxCut
             << " reverse_divergences " << starts << " nodes " << nodes << " branches " << branches
             << " pruned " << pruned << "\n";
    }
};
} // namespace
int main(int argc, char **argv) {
    if (argc != 5 && argc != 6) {
        std::cerr << "usage: prefix reference.txt ce126.in max_steps witness.in [--next-lap]\n";
        return 2;
    }
    try {
        static Search s;
        s.depth = std::stoi(argv[3]);
        s.output = argv[4];
        if (argc == 6) {
            check(std::string(argv[5]) == "--next-lap", "unknown option");
            s.extraLap = 1;
        }
        s.goal(argv[1]);
        s.seed(argv[2]);
        s.run();
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 2;
    }
}
