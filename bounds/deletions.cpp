// Exhaustive deletion tests. A successful test proves an infinite 104-highway
// by matching an entire future corridor. No simulation timeout is a success.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
constexpr int width = 512, radius = width / 2;
constexpr int increment[] = {width, 1, -width, -1};
using Grid = std::array<unsigned char, width * width>;
struct Cell {
    int x, y;
    Cell plus(Cell q) const { return {x + q.x, y + q.y}; }
    Cell rotate(int d) const {
        Cell a = *this;
        while (d-- > 0)
            a = {a.y, -a.x};
        return a;
    }
    bool inside() const { return x >= -radius && x < radius && y >= -radius && y < radius; }
    int offset() const { return x + width * y; }
    int index() const { return offset() + radius * (width + 1); }
    bool operator<(Cell q) const { return std::tie(x, y) < std::tie(q.x, q.y); }
};
Cell point(int index) { return {index % width - radius, index / width - radius}; }
void require(bool value, const char *message) {
    if (!value)
        throw std::logic_error(message);
}

// The 17 bits seen as black on a first read of phase 24 of the highway.
// The incoming direction is north. No other initial mark is needed.
const std::set<Cell> black = {{-1, 2}, {0, -1}, {0, 1}, {0, 2}, {1, -1}, {1, 2},
                              {2, -1}, {2, 0},  {2, 1}, {2, 3}, {3, -2}, {3, -1},
                              {3, 0},  {3, 1},  {3, 3}, {4, 1}, {4, 2}};
constexpr Cell shift{-2, -2};
Grid grid{}, initial{};
int head, heading;
std::vector<int> original;
std::uint32_t suffix = 0;
std::vector<std::pair<int, int>> required[4];
std::vector<Cell> rays[4];
std::set<Cell> footprint;

bool corridor(Cell p) {
    for (Cell a : footprint)
        if (p.x - a.x == p.y - a.y && p.x <= a.x && (a.x - p.x) % 2 == 0)
            return true;
    return false;
}

void prove_period(const std::string &challenge) {
    std::ifstream f(challenge);
    std::string line, word;
    while (std::getline(f, line)) {
        auto b = line.find('"');
        if (b != std::string::npos && line.find('"', b + 1) == b + 105)
            word = line.substr(b + 1, 104);
    }
    require(word.size() == 104, "Missing challenge word");
    int p = Cell{0, 0}.index(), d = 0;
    for (Cell q : black)
        grid[q.index()] = 1;
    for (int t = 0; t < 104; t++) {
        footprint.insert(point(p));
        require(word[(t + 24) % 104] == (grid[p] ? 'L' : 'R'), "Wrong turn");
        suffix = 2 * suffix + grid[p];
        d = (d + 1 + 2 * grid[p]) % 4;
        grid[p] ^= 1;
        p += increment[d];
    }
    require(d == 0 && p == shift.index() && footprint.size() == 43, "Wrong endpoint");
    for (Cell q : black)
        require(footprint.count(q), "Non-footprint mark");
    // Compare finite supports in the translated frame. Every difference
    // must lie off the union of F+k*shift for k >= 0.
    std::set<Cell> delta = black;
    for (int i = 0; i < width * width; i++)
        if (grid[i]) {
            auto q = point(i).plus({2, 2});
            if (!delta.erase(q))
                delta.insert(q);
        }
    for (Cell q : delta)
        require(!corridor(q), "Period changes its future");
    for (int h = 0; h < 4; h++)
        for (Cell q : footprint) {
            required[h].push_back({q.rotate(h).offset(), int(black.count(q))});
            bool covered = false;
            for (Cell z : footprint)
                if (q.x < z.x && z.x - q.x == z.y - q.y && (z.x - q.x) % 2 == 0)
                    covered = true;
            if (!covered)
                rays[h].push_back(q.rotate(h));
        }
}

// Check every site of the infinite corridor that can contain a black cell.
// Beyond the array the actual and required boards are both white.
bool highway(int p, int d) {
    Cell origin = point(p);
    if (std::abs(origin.x) > radius - 6 || std::abs(origin.y) > radius - 6)
        return false;
    for (auto [offset, c] : required[d])
        if (grid[p + offset] != c)
            return false;
    const Cell stride = shift.rotate(d);
    for (Cell a : rays[d]) {
        for (Cell q = origin.plus(a); q.inside(); q = q.plus(stride)) {
            if (!grid[q.index()])
                continue;
            Cell local = {q.x - origin.x, q.y - origin.y};
            if (!black.count(local.rotate((4 - d) % 4)))
                return false;
        }
    }
    return true;
}

int trial(int limit) {
    grid = initial;
    int p = head, d = heading;
    std::uint32_t tail = 0;
    for (int i = 0; i < limit;) {
        constexpr int block = 112;
        Cell q = point(p);
        // An ant cannot reach the array boundary in the next block.
        if (std::max(std::abs(q.x), std::abs(q.y)) >= radius - block - 1)
            return -1;
        int stop = std::min(i + block, limit);
        while (i < stop) {
            ++i;
            int c = grid[p];
            d = (d + 1 + 2 * c) % 4;
            grid[p] ^= 1;
            p += increment[d];
            tail = 2 * tail + c;
            // Only a filter for efficiency. A match always needs the full test.
            if (tail == suffix && highway(p, d))
                return i;
        }
    }
    return -1;
}

void load(const std::string &file) {
    std::ifstream f(file);
    int t, x, y, n;
    require(bool(f >> t >> x >> y >> heading >> n), "Bad board header");
    require(heading >= 0 && heading < 4 && Cell{x, y}.inside() && n >= 1 && n <= 1000,
            "Bad pose or count");
    head = Cell{x, y}.index();
    while (n--) {
        require(bool(f >> x >> y) && Cell{x, y}.inside(), "Bad mark");
        int p = Cell{x, y}.index();
        require(!initial[p], "Duplicate mark");
        original.push_back(p);
        initial[p] = 1;
    }
    std::string extra;
    require(!(f >> extra), "Extra input");
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 5) {
        std::cerr << "usage: deletions seed.in lean/Challenge.lean max_deleted step_limit\n";
        return 1;
    }
    prove_period(argv[2]);
    load(argv[1]);
    int maximum = std::stoi(argv[3]), limit = std::stoi(argv[4]);
    require(maximum > 0 && maximum <= int(original.size()) && maximum <= 5 && limit > 0 &&
                limit <= 10000000,
            "Out of range");
    long long failures = 0;
    for (int size = 1; size <= maximum; size++) {
        long long count = 0, missing = 0;
        int longest = 0;
        std::vector<int> selected;
        auto enumerate = [&](auto &&self, int k, int a) -> void {
            if (!k) {
                int t = trial(limit);
                count++;
                if (t < 0) {
                    missing++;
                    if (missing <= 10) {
                        std::cerr << "Uncertified after deleting";
                        for (int id : selected)
                            std::cerr << " " << id;
                        std::cerr << "\n";
                    }
                }
                longest = std::max(longest, t);
                return;
            }
            for (int j = a; j <= int(original.size()) - k; j++) {
                initial[original[j]] = 0;
                selected.push_back(j);
                self(self, k - 1, j + 1);
                selected.pop_back();
                initial[original[j]] = 1;
            }
        };
        enumerate(enumerate, size, 0);
        std::cout << "deleted " << size << " cases " << count << " uncertified " << missing
                  << " max witness time " << longest << std::endl;
        failures += missing;
    }
    return failures ? 1 : 0;
}
