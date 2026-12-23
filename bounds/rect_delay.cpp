// Exact reverse search for the signed four-corner grammar.
// Use through rect_delay.py, which computes the terminal partial boards,
// checks the automaton and independently replays every retained witness.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {
constexpr int states = 20, max_budget = 96;
constexpr char white = '0', black = '1', unknown = '?';

void check(bool ok) {
    if (!ok)
        throw std::logic_error("inconsistent partial board or search state");
}

struct Site {
    int pos, heading;
    char color;
};

struct Root {
    int cost, phase, state;
};

struct Certificate {
    int x = -8, y = -8, phase = 89;
    std::string word;
};

class Search {
    int budget, x = 0, y = 0, phase = 0;
    int edge[states][2], cutoff[max_budget+1][states];
    std::array<int, max_budget+1> best;
    std::array<Certificate, max_budget+1> witness;
    int step[4]{};
    char prefix[max_budget]{};
    std::string board;
    std::uint64_t nodes = 0;

    // Strict improvement is impossible at or above this threshold.
    void refresh() {
        for (int d = budget; d >= 0; --d)
            for (int s = 0; s < states; ++s) {
                int limit = best[d];
                if (d < budget)
                    for (int a : {0, 1}) {
                        int u = edge[s][a];
                        if (u >= 0)
                            limit = std::max(limit, cutoff[d+1][u] + 1 - 2*a);
                    }
                cutoff[d][s] = limit;
            }
    }

    void visit(int p, int h, int n, int d, int s) {
        ++nodes;
        check(s >= 0);
        if (n >= cutoff[d][s])
            return;
        if (n < best[d]) {
            std::string word(prefix, prefix+d);
            std::reverse(word.begin(), word.end());
            for (int i = d; i <= budget && best[i] > n; ++i) {
                witness[i] = {x, y, phase, word};
                best[i] = n;
            }
            refresh();
        }
        if (d == budget)
            return;
        int q = p - step[h];
        char old = board[q];
        if (old != white) {
            board[q] = white;
            prefix[d] = 'R';
            visit(q, (h+3)%4, n-(old == black), d+1, edge[s][0]);
        }
        if (old != black) {
            board[q] = black;
            prefix[d] = 'L';
            visit(q, (h+1)%4, n+1, d+1, edge[s][1]);
        }
        board[q] = old;
    }

public:
    explicit Search(int d) : budget(d) {
        check(0 <= d && d <= max_budget);
        // The phase-89 witness at the smallest legal pair.
        best.fill(475);
        for (auto &row : edge)
            for (int &s : row)
                check(bool(std::cin >> s) && -1 <= s && s < states);
        refresh();
    }

    void solve() {
        int radius;
        std::string word;
        check(bool(std::cin >> x >> y >> radius >> word >> board));
        check(-8 <= x && x <= 0 && -8 <= y && y <= 0);
        check(budget <= radius && radius <= 256);
        int width = 2*radius + 1;
        check(int(board.size()) == width*width);
        step[0] = width;
        step[1] = 1;
        step[2] = -width;
        step[3] = -1;
        int p = (radius + 40 + 2*y)*width + radius - 8 - 2*x, h = 0;
        std::vector<Site> path;
        for (char turn : word) {
            // Every reverse search stays in the rectangle by unit speed.
            check(budget <= p/width && p/width < width-budget);
            check(budget <= p%width && p%width < width-budget);
            check(turn == 'R' || turn == 'L');
            path.push_back({p, h, turn == 'L' ? black : white});
            h = (h + (turn == 'L' ? 3 : 1)) % 4;
            p += step[h];
        }
        check(h == 0 && p == (radius+42+2*y)*width + radius-10-2*x);
        int n = int(std::count(board.begin(), board.end(), black));
        check(n == 773 + 16*(x+y));

        const auto terminal = board;
        std::vector<Root> roots;
        int s = 0, low = n;
        for (int i = int(path.size())-1; i >= 0; --i) {
            auto [q, heading, color] = path[i];
            check(board[q] == unknown || board[q] != color);
            n += (color == black) - (board[q] == black);
            board[q] = color;
            low = std::min(low, n);
            s = edge[s][color == black];
            check(s >= 0);
            // A prescribed predecessor at a positive phase gives the
            // preceding reference turn, already covered one phase earlier.
            if (budget > 0 && n < cutoff[0][s] && (i == 0 || board[q-step[heading]] == unknown))
                roots.push_back({n, i, s});
        }
        check(n == 741 + 16*(x+y) && low == 731 + 16*(x+y));
        std::sort(roots.begin(), roots.end(), [](Root a, Root b) {
            return std::tie(a.cost, a.phase) < std::tie(b.cost, b.phase);
        });
        // Reconstruct root masks on demand instead of retaining a grid per root.
        auto start = nodes;
        for (auto root : roots) {
            if (root.cost >= cutoff[0][root.state])
                continue;
            phase = root.phase;
            board = terminal;
            for (int i = int(path.size())-1; i >= phase; --i)
                board[path[i].pos] = path[i].color;
            visit(path[phase].pos, path[phase].heading, root.cost, 0, root.state);
        }
        std::cerr << "pair (" << x << ',' << y << ") visited " << nodes-start << " nodes\n";
    }

    void output() const {
        for (int d = 0; d <= budget; ++d)
            if (d == 0 || best[d] < best[d-1]) {
                const auto &w = witness[d];
                check(int(w.word.size()) == d);
                std::cout << d << ' ' << best[d] << ' ' << w.x << ' ' << w.y << ' '
                          << w.phase << ' ' << (d ? w.word : "-") << '\n';
            }
    }
};
} // namespace

int main() {
    int budget, count;
    check(bool(std::cin >> budget >> count) && 1 <= count && count <= 6);
    Search search(budget);
    for (int i = 0; i < count; ++i)
        search.solve();
    search.output();
}
