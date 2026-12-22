// Exact optimization for a bounded startup before joining a Gundersen suffix.
// Usage from the repository root: g++ -O3 -std=c++17 bounds/bounded.cpp -o bounds/bounded
//   bounds/bounded 80 | python3 bounds/witnesses.py
// No heuristic timeout. Each output row is a witness for a new minimum.
// See README.md in this directory for the proof of coverage.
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
constexpr int W = 256, origin = (W + 1) * (W / 2), area = W * W;
constexpr int stride[4] = {W, 1, -W, -1};
constexpr int free_bit = 2, max_delay = 128;
using Grid = std::array<std::uint8_t, area>;

int x(int p) { return p % W - W / 2; }
int y(int p) { return p / W - W / 2; }
int cell(int a, int b) { return origin + a + W * b; }
int partner(int p) { return p + (x(p) < 0 ? 2 : -2) + W * (y(p) < 0 ? 2 : -2); }

void require(bool ok) {
    if (!ok)
        throw std::logic_error("board, range or invariant error");
}
Grid input() {
    Grid g{};
    std::ifstream f("sources/gundersen741.txt");
    std::string row;
    int i = 0;
    while (f >> row) {
        require(i < 86 && row.size() == 78);
        for (int j = 0; j < 78; ++j) {
            require(row[j] == 'X' || row[j] == '.');
            g[cell(j - 38, 46 - i)] = row[j] == 'X';
        }
        ++i;
    }
    require(i == 86 && std::count(g.begin(), g.end(), 1) == 741);
    return g;
}

// Read the turn stream in reverse chronological order. The forbidden words are
// palindromes. Each state is the longest suffix that is a proper prefix of one.
struct Machine {
    std::vector<std::string> prefixes;
    int next[32][2]{};
    Machine() {
        using std::string;
        const std::vector<string> banned{"00000", "10001", "0100001000010"};
        for (auto &word : banned)
            for (size_t i = 0; i < word.size(); ++i) {
                string s = word.substr(0, i);
                if (std::find(prefixes.begin(), prefixes.end(), s) == prefixes.end())
                    prefixes.push_back(s);
            }
        require(prefixes.size() == 20 && prefixes[0].empty());
        for (size_t i = 0; i < prefixes.size(); ++i)
            for (int c : {0, 1}) {
                string s = prefixes[i] + char('0' + c);
                auto ends = [&](const string &a) {
                    return a.size() <= s.size() && s.compare(s.size() - a.size(), a.size(), a) == 0;
                };
                int target = 0;
                for (size_t j = 0; j < prefixes.size(); ++j) {
                    if (ends(prefixes[j]) && prefixes[j].size() > prefixes[target].size())
                        target = int(j);
                }
                if (std::any_of(banned.begin(), banned.end(), ends))
                    target = -1;
                next[i][c] = target;
            }
    }
} machine;

struct Root {
    int phase, p, h, cost, state;
    Grid u;
};
struct Witness {
    int phase, p, h;
    std::vector<int> black;
};
struct Search {
    int D, phase = 0;
    Grid u{};
    std::uint64_t nodes = 0;
    std::array<int, max_delay + 1> best{};
    std::array<Witness, max_delay + 1> witness;
    int threshold[max_delay + 1][32]{};

    explicit Search(int delay) : D(delay) {
        best.fill(1000);
        update_bounds();
    }

    // From depth d, a path with turns c_1...c_r can lower the required
    // population by at most sum (1-2*c_i). Allow all words accepted by the
    // small automaton, a superset of ant paths. Include stopping immediately.
    void update_bounds() {
        for (int d = D; d >= 0; --d)
            for (int s = 0; s < int(machine.prefixes.size()); ++s) {
                int a = best[d];
                if (d < D)
                    for (int c : {0, 1}) {
                        int j = machine.next[s][c];
                        if (j >= 0)
                            a = std::max(a, threshold[d + 1][j] + 1 - 2 * c);
                    }
                threshold[d][s] = a;
            }
    }
    void record(int p, int h, int d, int n) {
        Witness z{phase, p, h, {}};
        for (int q = 0; q < area; ++q)
            if (u[q] == 1)
                z.black.push_back(q);
        require(int(z.black.size()) == n);
        for (int i = d; i <= D && n < best[i]; ++i) {
            best[i] = n;
            witness[i] = z;
        }
        update_bounds();
    }

    // u is the partial board at the current cut. The previous square is
    // forced by the current pose. Entering a free square with a predecessor
    // white color costs 0, with a predecessor black color costs 1.
    void visit(int p, int h, int d, int n, int state) {
        ++nodes;
        require(state >= 0);
        if (n >= threshold[d][state])
            return;
        if (n < best[d])
            record(p, h, d, n);
        if (d == D)
            return;
        int q = p - stride[h], old = u[q];
        if (old != 0) {
            u[q] = 0;
            visit(q, (h + 3) % 4, d + 1, n - (old == 1), machine.next[state][0]);
        }
        if (old != 1) {
            u[q] = 1;
            visit(q, (h + 1) % 4, d + 1, n + 1, machine.next[state][1]);
        }
        u[q] = old;
    }

    void run() {
        auto b = input();
        int p = cell(-8, 40), h = 0, t = 0;
        Grid first{};
        // Use m(t) >= 731+32*k and gain <= floor((D+6)/2). At most
        // three laps are relevant for D<=128. There is a witness at t=89.
        for (int k = 0; k == 0 || 731 + 32 * k - (D + 6) / 2 < best[0]; ++k) {
            require(k <= 2);
            int length = 2488 + 128 * k;
            std::vector<int> pos, heading, turns;
            for (int i = 0; i < length; ++i) {
                require(std::abs(x(p)) <= 56 && std::abs(y(p)) <= 56);
                pos.push_back(p);
                heading.push_back(h);
                turns.push_back(b[p]);
                if (!k)
                    first[p] = 1;
                h = (h + 1 + 2 * b[p]) % 4;
                b[p] ^= 1;
                p += stride[h];
            }
            require(p == cell(-10 - 2 * k, 42 + 2 * k) && h == 0);
            // At lap k+1 precisely those cells are live whose f^(k+1)
            // image eventually visits the lap-zero footprint.
            u.fill(free_bit);
            for (int q = 0; q < area; ++q) {
                int v = q;
                for (int i = 0; i <= k; ++i)
                    v = partner(v);
                for (int j = 0; j < W / 4 + 3; ++j) {
                    if (first[v]) {
                        u[q] = b[q];
                        break;
                    }
                    v = partner(v);
                }
                require(first[v] || partner(partner(v)) == v);
            }
            int n = std::count(u.begin(), u.end(), 1);
            require(n == 741 + 32 * (k + 1));
            std::vector<Root> roots;
            int state = 0, min_cost = 10000;
            for (int i = length - 1; i >= 0; --i) {
                int q = pos[i], a = heading[i];
                require(u[q] == free_bit || u[q] == 1 - turns[i]);
                n += turns[i] - (u[q] == 1);
                u[q] = turns[i];
                state = machine.next[state][turns[i]];
                require(state >= 0);
                min_cost = std::min(min_cost, n);
                if (n < best[0]) {
                    phase = t + i;
                    record(q, a, 0, n);
                }
                // If q-stride[a] is live, then the preceding step must be
                // the reference step. The same join is covered one step earlier.
                if (D && (t + i == 0 || u[q - stride[a]] == free_bit) && n < threshold[0][state])
                    roots.push_back({t + i, q, a, n, state, u});
            }
            require(min_cost == 731 + 32 * k && n == 741 + 32 * k);
            std::sort(roots.begin(), roots.end(), [](const Root &a, const Root &b) {
                if (a.cost != b.cost)
                    return a.cost < b.cost;
                return a.phase < b.phase;
            });
            for (const Root &r : roots) {
                phase = r.phase;
                u = r.u;
                visit(r.p, r.h, 0, r.cost, r.state);
            }
            t += length;
            std::cerr << "lap " << k << ", total nodes " << nodes << ", best at delay <= " << D
                      << " is " << best[D] << '\n';
        }
        for (int d = 0; d <= D; ++d)
            if (d == 0 || best[d] < best[d - 1]) {
                const auto &r = witness[d];
                std::cout << "{\"delay\":" << d << ",\"count\":" << best[d]
                          << ",\"phase\":" << r.phase << ",\"pos\":[" << x(r.p) << ',' << y(r.p)
                          << "],\"heading\":" << r.h << ",\"black\":[";
                bool comma = false;
                for (int q : r.black) {
                    std::cout << (comma ? "," : "") << '[' << x(q) << ',' << y(q) << ']';
                    comma = true;
                }
                std::cout << "]}\n";
            }
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
    int delay = std::stoi(argv[1]);
    require(0 <= delay && delay <= max_delay);
    Search(delay).run();
}
