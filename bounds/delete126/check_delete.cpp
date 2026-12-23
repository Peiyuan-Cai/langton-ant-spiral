// Exhaustively delete a specified number of dark cells and test for an eternal
// primitive period-104 highway. Unknown cases are reported, never presumed safe.
// Build: c++ -std=c++20 -O3 -march=native check_delete.cpp -o check_delete
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;

constexpr int period = 104;
// Ant.w in lean/Challenge.lean. White turns R, black turns L.
constexpr char standard[] = "LLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRL"
                            "RLLRRLLLLRRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRR";
static_assert(sizeof(standard) == period + 1);
struct Cell {
    int x, y;
    bool operator==(const Cell&) const = default;
};

void check(bool condition, const char* why) {
    if (!condition) throw runtime_error(why);
}

struct Input {
    int x, y, heading;
    vector<Cell> marks;

    explicit Input(const string& path) {
        ifstream file(path);
        int unused, count;
        file >> unused >> x >> y >> heading >> count;
        check(bool(file) && -60 <= x && x <= 60 && -60 <= y && y <= 60 &&
              0 <= heading && heading < 4 && 0 < count && count <= 256, "Bad header");
        for (int i = 0; i < count; ++i) {
            Cell p;
            file >> p.x >> p.y;
            check(bool(file) && -60 <= p.x && p.x <= 60 && -60 <= p.y && p.y <= 60,
                  "Bad coordinates");
            check(find(marks.begin(), marks.end(), p) == marks.end(), "Repeated mark");
            marks.push_back(p);
        }
        string extra;
        check(!(file >> extra), "Trailing data");
    }
};

struct Witness {
    // A nonnegative start certifies a highway. A negative start is inconclusive.
    int start, x, y, d, dx, dy;
};

struct Runner {
    int width = 0, middle = 0;
    int step[4]{};
    vector<unsigned char> board, parity;
    array<int, period> sites{};

    explicit Runner(int size) : width(size), middle(size / 2),
                                board(size * size), parity(size * size) {
        step[0] = width;
        step[1] = 1;
        step[2] = -width;
        step[3] = -1;
    }

    int index(int x, int y) const { return (y + middle) * width + x + middle; }
    int x(int p) const { return p % width - middle; }
    int y(int p) const { return p / width - middle; }
    bool inside(int x, int y) const {
        return -middle <= x && x < middle && -middle <= y && y < middle;
    }

    // board holds the post-block colors. Mark the parity of the number of
    // visits, so board[p] XOR parity[p] recovers its pre-block color.
    bool highway(int dx, int dy) {
        for (int p : sites) parity[p] ^= 1;
        bool ok = true;
        for (int q : sites) {
            int a = x(q), b = y(q);
            while (inside(a, b)) {
                int p = index(a, b);
                int before = board[p] ^ parity[p];
                a += dx;
                b += dy;
                int after = inside(a, b) ? board[index(a, b)] : 0;
                if (after != before) {
                    ok = false;
                    break;
                }
            }
            if (!ok) break;
        }
        for (int p : sites) parity[p] ^= 1;
        if (ok) {
            // Recover pre-visit colors in reverse order, then restore the board.
            string turns(period, '?');
            for (int i = period; i-- > 0;) {
                board[sites[i]] ^= 1;
                turns[i] = board[sites[i]] ? 'L' : 'R';
            }
            for (int p : sites) board[p] ^= 1;
            static const string doubled = string(standard) + standard;
            check(doubled.find(turns) != string::npos, "Unexpected highway word");
        }
        return ok;
    }

    Witness run(const Input& input, const vector<int>& erased, int blocks) {
        fill(board.begin(), board.end(), 0);
        for (auto [a,b] : input.marks) board[index(a,b)] = 1;
        for (int i : erased) {
            auto [a,b] = input.marks.at(i);
            board[index(a,b)] = 0;
        }
        int p = index(input.x, input.y), d = input.heading;
        for (int n = 0; n < blocks; ++n) {
            int x0 = x(p), y0 = y(p), in = d;
            // Moves alternate axes. Neither coordinate can change by more
            // than 52 during any block. Restart on a larger grid if needed.
            if (!inside(x0 - 52, y0 - 52) || !inside(x0 + 52, y0 + 52))
                return {-2, x0, y0, d, 0, 0};
            for (int& q : sites) {
                q = p;
                int bit = board[p];
                board[p] ^= 1;
                d = (d + 1 + 2 * bit) % 4;
                p += step[d];
            }
            if (d != in) continue;
            int dx = x(p) - x0, dy = y(p) - y0;
            if (abs(dx) == 2 && abs(dy) == 2 && highway(dx, dy))
                return {n * period, x0, y0, in, dx, dy};
        }
        return {-1, x(p), y(p), d, 0, 0};
    }
};

struct Survey {
    const Input& input;
    int blocks;
    ofstream ledger;
    vector<int> erased;
    vector<Runner> solvers;
    uint64_t total = 0, unresolved = 0;
    int latest = -1;
    array<uint64_t,4> directions{};
    vector<int> latestSet;

    Survey(const Input& input, int b, const string& path) : input(input), blocks(b) {
        if (!path.empty()) {
            ledger.open(path);
            check(bool(ledger), "Cannot open output");
        }
        solvers.emplace_back(256);
    }

    void trial() {
        ++total;
        auto w = solvers[0].run(input, erased, blocks);
        for (size_t k = 1; w.start == -2 && k <= 4; ++k) {
            if (k >= solvers.size()) solvers.emplace_back(256 << k);
            w = solvers[k].run(input, erased, blocks);
        }
        if (ledger.is_open() || w.start < 0) {
            ostream& out = ledger.is_open() ? ledger : cerr;
            for (int i : erased) out << i << ' ';
            out << w.start << ' ' << w.x << ' ' << w.y << ' ' << w.d << ' '
                << w.dx << ' ' << w.dy << '\n';
        }
        if (w.start < 0) {
            ++unresolved;
            if (ledger.is_open()) {
                cerr << "Unresolved " << w.start;
                for (int i : erased) cerr << ' ' << i;
                cerr << '\n';
            }
        } else {
            ++directions[2 * (w.dx > 0) + (w.dy > 0)];
            if (w.start > latest) {
                latest = w.start;
                latestSet = erased;
            }
        }
        if (total % 10000 == 0)
            cerr << "cases=" << total << " unresolved=" << unresolved << " latest=" << latest
                 << " cpu=" << double(clock()) / CLOCKS_PER_SEC << '\n';
    }

    void enumerate(int begin, int left) {
        if (!left) {
            trial();
            return;
        }
        for (int i = begin; i + left <= int(input.marks.size()); ++i) {
            erased.push_back(i);
            enumerate(i + 1, left - 1);
            erased.pop_back();
        }
    }

    void run(int count) {
        enumerate(0, count);
        if (ledger.is_open()) {
            ledger.close();
            check(bool(ledger), "Could not write witness list");
        }
        cout << "{\"deleted\":" << count << ",\"cases\":" << total
             << ",\"unresolved\":" << unresolved << ",\"latest_start\":" << latest
             << ",\"indices\":[";
        for (size_t i = 0; i < latestSet.size(); ++i)
            cout << (i ? "," : "") << latestSet[i];
        cout << "],\"SW_NW_SE_NE\":[" << directions[0] << ',' << directions[1] << ','
             << directions[2] << ',' << directions[3] << "]}\n";
    }
};
}  // namespace

int main(int argc, char** argv) try {
    if (argc != 4 && argc != 5) {
        std::cerr << "Usage: check_delete seed.in count blocks [ledger]\n";
        return 2;
    }
    Input input(argv[1]);
    int count = std::stoi(argv[2]), blocks = std::stoi(argv[3]);
    check(0 <= count && count <= 5 && count <= int(input.marks.size()), "Bad deletion count");
    check(0 < blocks && blocks <= 100000, "Bad block limit");
    Survey survey(input, blocks, argc == 5 ? argv[4] : "");
    survey.run(count);
    return survey.unresolved ? 1 : 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
