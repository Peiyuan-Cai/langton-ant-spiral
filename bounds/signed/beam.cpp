// Reverse beam for the signed (-8,-8) target. Only the independent
// replayer decides whether the resulting candidate actually works.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using U = std::uint64_t;
constexpr int width = 128, area = width*width, beam = 1000;
constexpr int stride[4] = {width, 1, -width, -1};
int x(int q) { return q%width - 64; }
int y(int q) { return q/width - 64; }
int site(int a, int b) { return a+64 + width*(b+64); }

struct Bits {
    U row[area/64]{};
    bool get(int q) const { return (row[q/64] >> (q%64)) & 1; }
    void flip(int q) { row[q/64] ^= U(1) << (q%64); }
};

struct State {
    Bits black, unknown;
    int p = site(8,24), h = 0, time = 0, n = 0, removed = 0;
    int previous() const { return p-stride[h]; }

    void write(const char *file) const {
        std::ofstream out(file);
        out << time << ' ' << x(p) << ' ' << y(p) << ' ' << h << ' ' << n << '\n';
        for (int q = 0; q < area; ++q)
            if (black.get(q))
                out << x(q) << ' ' << y(q) << '\n';
        if (!out)
            throw std::runtime_error("could not write the candidate");
    }
};

State initial;
int best = 485, slack;

// Undo one chosen read at a new site, then all forced reads up to the
// next branch. On the first call there is no chosen read.
enum Result { discard, branch, success };
Result advance(State &s, int choice) {
    for (int i = 0; i < 3000; ++i) {
        int q = s.previous();
        if (std::abs(x(q)) > 58 || std::abs(y(q)) > 58 ||
            s.n > best + slack || s.time > 45000)
            return discard;
        bool after = s.black.get(q), before = !after;
        if (s.unknown.get(q)) {
            if (i || choice < 0)
                return branch;
            s.unknown.flip(q);
            before = choice;
        }
        if (before != after) {
            s.black.flip(q);
            s.n += before ? 1 : -1;
            if (initial.black.get(q))
                s.removed += before ? -1 : 1;
        }
        s.p = q;
        s.h = (s.h + 3 - 2*int(before)) % 4;
        ++s.time;
        best = std::min(best, s.n);
        if (best <= 306)
            return success;
    }
    return discard;
}

struct Item {
    int index, pose;
    U hash;
    double score;
    bool operator<(const Item &o) const { return score < o.score; }
};

void solve(const char *output) {
    // Start at the sixth trial of the original parameter sweep.
    std::mt19937_64 random(756);
    random.discard(6778988);
    auto draw = [&]() { return (random() >> 11) * (1./9007199254740992.); };
    double removal = 0.75*draw()-0.20, distance = draw();
    double density = 0.22*draw()-0.08, noise = 0.1+4*draw();
    int radius = 1+random()%5, capacity = 2+random()%20, copies = 1+random()%4;
    slack = 38+random()%35;
    std::vector<State> current(beam), next(2*beam);
    std::vector<Item> rank;
    int n = 1;
    current[0] = initial;
    if (advance(current[0], -1) != branch)
        throw std::runtime_error("unexpected forced prefix");
    for (int g = 0; g < 900 && n; ++g) {
        rank.clear();
        for (int i = 0; i < 2*n; ++i) {
            State &s = next[i];
            s = current[i/2];
            Result result = advance(s, i%2);
            if (result == success) {
                s.write(output);
                std::cout << "Found " << best << " cells at delay " << s.time << '\n';
                return;
            }
            if (result == discard)
                continue;
            int z = s.previous(), pose = 4*z+s.h;
            U key = pose;
            int near = 2*radius+1, count = 0;
            for (int a = -radius; a <= radius; ++a)
                for (int b = -radius; b <= radius; ++b) {
                    int q = z+a+b*width;
                    bool black = s.black.get(q);
                    if (black) {
                        near = std::min(near, std::abs(a)+std::abs(b));
                        ++count;
                    }
                    key = (key ^ U(black + 2*s.unknown.get(q))) * 1099511628211ULL;
                }
            double score = s.n - removal*s.removed + distance*near - density*count + noise*draw();
            rank.push_back({i, pose, key, score});
        }
        std::sort(rank.begin(), rank.end());
        std::unordered_map<U,int> hits;
        std::array<int, 4*area> poses{};
        n = 0;
        for (auto item : rank) {
            if (poses[item.pose] >= capacity || hits[item.hash]++ >= copies)
                continue;
            ++poses[item.pose];
            current[n++] = next[item.index];
            if (n >= beam)
                break;
        }
    }
    throw std::runtime_error("the search did not reach the intended witness");
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "usage: beam mask.txt candidate.in\n";
        return 1;
    }
    std::ifstream input(argv[1]);
    int a, b, c;
    while (input >> a >> b >> c) {
        if (std::abs(a) >= 64 || std::abs(b) >= 64 || c < 0 || c > 2)
            throw std::runtime_error("invalid mask entry");
        if (c == 1) {
            initial.black.flip(site(a,b));
            ++initial.n;
        }
        if (c == 2)
            initial.unknown.flip(site(a,b));
    }
    if (initial.n != 485)
        throw std::runtime_error("incorrect signed target");
    solve(argv[2]);
}
