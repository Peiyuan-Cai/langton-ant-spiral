// Search a rectangle of editable initial cells in a two-color Langton ant.
// Every step outside the rectangle must match the given parent trajectory.
// See README.md for file formats and the 137-to-135 positive control.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int side = 128;
constexpr int size = side * side;
constexpr int origin = 64 * side + 64;
constexpr int delta[] = {side, 1, -side, -1};  // N, E, S, W
constexpr unsigned char unknown = 2;
using Colors = std::array<unsigned char, size>;

void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

int index(int x, int y) {
    require(-64 <= x && x < 64 && -64 <= y && y < 64, "cell out of range");
    return origin + x + side * y;
}
int xOf(int p) { return p % side - 64; }
int yOf(int p) { return p / side - 64; }

struct Pose {
    int p, d;
    bool operator==(Pose b) const { return p == b.p && d == b.d; }
};

Pose readPose(std::istream& input) {
    int x, y, d;
    require(bool(input >> x >> y >> d) && d >= 0 && d < 4, "invalid pose");
    return {index(x, y), d};
}

Pose turn(Pose a, int color) {
    int d = (a.d + 1 + 2 * color) % 4;
    return {a.p + delta[d], d};
}

struct Board {
    int steps;
    Pose start;
    Colors black{};

    int count() const {
        return std::count(black.begin(), black.end(), 1);
    }

    void write(const std::string& path) const {
        std::ofstream out(path);
        out << steps << ' ' << xOf(start.p) << ' ' << yOf(start.p) << ' '
            << start.d << ' ' << count() << '\n';
        for (int z = 0; z < size; ++z)
            if (black[z]) out << xOf(z) << ' ' << yOf(z) << '\n';
        out.close();
        require(bool(out), "could not write board");
    }
};

Board readBoard(const std::string& path) {
    std::ifstream input(path);
    Board a;
    require(bool(input >> a.steps) && a.steps >= 0 && a.steps <= 200000,
            "invalid joining time");
    a.start = readPose(input);
    int n;
    require(bool(input >> n) && 0 <= n && n <= size, "invalid mark count");
    for (int i = 0; i < n; ++i) {
        int x, y;
        require(bool(input >> x >> y), "missing mark");
        int z = index(x, y);
        require(!a.black[z], "duplicate mark");
        a.black[z] = 1;
    }
    std::string extra;
    require(!(input >> extra), "extra board data");
    return a;
}

struct Goal {
    Pose end;
    Colors required;

    explicit Goal(const std::string& path) {
        std::ifstream input(path);
        end = readPose(input);
        required.fill(unknown);
        int n;
        require(bool(input >> n) && 0 <= n && n <= size, "invalid goal count");
        for (int i = 0; i < n; ++i) {
            int x, y, b;
            require(bool(input >> x >> y >> b) && (b == 0 || b == 1),
                    "invalid goal cell");
            int z = index(x, y);
            require(required[z] == unknown, "duplicate goal cell");
            required[z] = b;
        }
        std::string extra;
        require(!(input >> extra), "extra goal data");
    }

    std::vector<Pose> replay(const Board& board) const {
        Colors grid = board.black;
        Pose a = board.start;
        std::vector<Pose> path;
        for (int i = 0; i < board.steps; ++i) {
            require(-64 < xOf(a.p) && xOf(a.p) < 63 &&
                    -64 < yOf(a.p) && yOf(a.p) < 63, "replay reached arena edge");
            path.push_back(a);
            int old = a.p;
            a = turn(a, grid[old]);
            grid[old] ^= 1;
        }
        path.push_back(a);
        require(a == end, "endpoint mismatch");
        for (int z = 0; z < size; ++z)
            require(required[z] == unknown || required[z] == grid[z],
                    "protected color mismatch");
        return path;
    }
};

struct Box {
    int left, bottom, right, top;
    bool contains(int z) const {
        return left <= xOf(z) && xOf(z) <= right &&
               bottom <= yOf(z) && yOf(z) <= top;
    }
};

class Search {
    const Board& base;
    const Goal& goal;
    Box box;
    std::array<bool, size> inside{};
    Colors current{}, first{};
    struct Passage { Pose enter, leave; };
    struct Undo { int p; unsigned char color; };
    std::vector<Passage> passages;
    std::vector<Undo> trail;
    std::vector<int> editable;
    int outsideSteps = 0, maxMarks = -1;
    std::size_t maxInterior;
    std::uint64_t budget;
    bool solved = false;
    Board answer{};

    void finish() {
        answer = base;
        for (int z : editable) {
            int needed = goal.required[z];
            if (current[z] == unknown) {
                // An unread cell is left white unless the goal requires black.
                answer.black[z] = (needed == 1);
            } else {
                if (needed != unknown && needed != current[z]) return;
                answer.black[z] = first[z];
            }
        }
        if (answer.count() >= base.count()) return;
        answer.steps = outsideSteps + int(trail.size());
        goal.replay(answer);
        solved = true;
    }

    // Branch only on the first read of an unassigned cell. Between branches
    // explicit toggles can be undone by restoring a single trail of old colors.
    void visit(Pose a, std::size_t i, int used) {
        const auto before = trail.size();
        while (!solved && nodes < budget) {
            if (!inside[a.p]) {
                if (!(a == passages[i].leave)) break;
                if (++i == passages.size()) {
                    finish();
                    break;
                }
                a = passages[i].enter;
            }
            if (trail.size() >= maxInterior) {
                timeCapped = true;
                break;
            }
            ++nodes;
            int p = a.p;
            unsigned char c = current[p];
            if (c == unknown && used < maxMarks) {
                for (int bit : {0, 1}) {
                    Pose next = turn(a, bit);
                    if (!inside[next.p] && !(next == passages[i].leave)) continue;
                    first[p] = bit;
                    current[p] = 1 - bit;
                    trail.push_back({p, unknown});
                    visit(next, i, used + bit);
                    trail.pop_back();
                    current[p] = unknown;
                    if (solved) break;
                }
                break;
            }
            trail.push_back({p, c});
            if (c == unknown) first[p] = c = 0;
            current[p] = 1 - c;
            a = turn(a, c);
        }
        while (trail.size() > before) {
            Undo event = trail.back();
            trail.pop_back();
            current[event.p] = event.color;
        }
    }

public:
    std::uint64_t nodes = 0;
    bool timeCapped = false;

    Search(const Board& parent, const Goal& target, Box region,
           std::uint64_t maxNodes, int extra)
        : base(parent), goal(target), box(region), budget(maxNodes) {
        require(box.left <= box.right && box.bottom <= box.top &&
                box.left > -64 && box.right < 63 &&
                box.bottom > -64 && box.top < 63, "invalid rectangle");
        require((box.right - box.left + 1) * (box.top - box.bottom + 1) <= 1024,
                "rectangle too large for the recursive search");
        require(extra >= 0 && extra <= 200000 && budget > 0, "invalid budget");
        auto path = goal.replay(base);
        for (int p = 0; p < size; ++p) {
            if (!box.contains(p)) continue;
            inside[p] = true;
            editable.push_back(p);
            maxMarks += base.black[p];
            current[p] = unknown;
        }
        require(!inside[base.start.p] && !inside[goal.end.p],
                "start and end must lie outside the rectangle");
        for (int i = 0; i < base.steps; ++i) {
            if (!inside[path[i].p]) {
                ++outsideSteps;
                continue;
            }
            if (!inside[path[i - 1].p]) passages.push_back({path[i], {}});
            if (!inside[path[i + 1].p]) passages.back().leave = path[i + 1];
        }
        maxInterior = base.steps - outsideSteps + extra;
        std::cout << "passages " << passages.size() << "  parent interior steps "
                  << base.steps - outsideSteps << "  parent interior marks "
                  << maxMarks + 1 << '\n';
    }

    bool run(const std::string& output) {
        if (!passages.empty() && maxMarks >= 0) visit(passages.front().enter, 0, 0);
        if (solved) {
            answer.write(output);
            std::cout << "marks " << answer.count() << "  steps " << answer.steps;
        } else {
            std::cout << "no improvement  node cap reached " << (nodes >= budget)
                      << "  time cap reached " << timeCapped;
        }
        std::cout << "  nodes " << nodes << '\n';
        return solved;
    }
};
}  // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 4 || (argc >= 8 && argc <= 10),
                "usage: southBox target.goal parent.in output.in "
                "[left bottom right top [max_nodes [extra_steps]]]");
        Box region{-8, -21, 1, -16};
        if (argc >= 8) region = {std::stoi(argv[4]), std::stoi(argv[5]),
                                std::stoi(argv[6]), std::stoi(argv[7])};
        auto budget = argc >= 9 ? std::stoull(argv[8]) : 12000000ULL;
        int extra = argc >= 10 ? std::stoi(argv[9]) : 3500;
        const Goal goal(argv[1]);
        const Board parent = readBoard(argv[2]);
        Search search(parent, goal, region, budget, extra);
        return search.run(argv[3]) ? 0 : 2;
    } catch (const std::exception& problem) {
        std::cerr << problem.what() << '\n';
        return 1;
    }
}
