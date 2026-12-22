// Search a transformed half of an ant walk by skipping intervals of donor time.
// Build with c++ -std=c++20 -O2 search.cpp -o search
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using namespace std;
using Word = uint64_t;
constexpr int stride = 256, cells = stride * stride;
constexpr int step[4] = {stride, 1, -stride, -1};
using Grid = array<uint8_t, cells>;

int x(int p) { return p % stride - 128; }
int y(int p) { return p / stride - 128; }
int site(int x, int y) { return (y + 128) * stride + x + 128; }

void check(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

struct Pose {
    int p, d;
    void move(int bit) {
        d = (d + 1 + 2 * bit) % 4;
        p += step[d];
    }
    bool operator==(const Pose&) const = default;
};

struct Input {
    Pose pose{};
    Grid bit{}, known{};
    int duration = 0;

    Input(const string& path, bool goal) {
        ifstream in(path);
        int a, b, n, c = 1;
        if (!goal) {
            in >> duration;
            check(in.good() && 0 < duration && duration < 200000, "Bad duration");
        }
        in >> a >> b >> pose.d >> n;
        check(bool(in) && abs(a) <= 60 && abs(b) <= 60 && 0 <= pose.d &&
              pose.d < 4 && n >= 0 && n <= 16384, "Bad input header");
        pose.p = site(a, b);
        for (int i = 0; i < n; ++i) {
            in >> a >> b;
            if (goal) in >> c;
            check(bool(in) && -64 <= a && a < 64 && -64 <= b && b < 64 &&
                  (c == 0 || c == 1), "Bad cell");
            int p = site(a, b);
            check(!known[p], "Duplicate cell");
            bit[p] = c;
            known[p] = 1;
        }
        string extra;
        check(!(in >> extra), "Trailing data");
    }
};

struct Options {
    // axis indexes the coordinate PERPENDICULAR to the shift.
    int axis, side, cut, center, gap, width, allowance, extra;
    long long budget;
    int connector = 0, freeBlack = 2;
    int begin[2]{}, end[2]{};
    int early = 0, earlyLength = 0, bonus = 0;
    long long quota = 0;
    vector<pair<int, int>> otherWindows;
    bool memo = false, checkDemand = true, allowFree = false;
    string output;

    Options(int argc, char** argv) {
        if (argc >= 25 && string(argv[argc-1]) == "--allow-free") {
            allowFree = true;
            --argc;
        }
        check(argc == 13 || argc == 19 || argc == 20 || (argc >= 24 && argc % 2 == 0),
              "Expected goal donor output axis side cut center gap width allowance "
              "extra budget [length freeBlack begin1 end1 begin2 end2 [checkDemand [early earlyLength bonus quota [begin end ...] [--allow-free]]]]");
        output = argv[3];
        axis = stoi(argv[4]);
        side = stoi(argv[5]);
        cut = stoi(argv[6]);
        center = stoi(argv[7]);
        gap = stoi(argv[8]);
        width = stoi(argv[9]);
        allowance = stoi(argv[10]);
        extra = stoi(argv[11]);
        budget = stoll(argv[12]);
        if (argc >= 19) {
            memo = true;
            connector = stoi(argv[13]);
            freeBlack = stoi(argv[14]);
            begin[0] = stoi(argv[15]);
            end[0] = stoi(argv[16]);
            begin[1] = stoi(argv[17]);
            end[1] = stoi(argv[18]);
            if (argc >= 20) {
                int flag = stoi(argv[19]);
                check(flag == 0 || flag == 1, "Bad checkDemand flag");
                checkDemand = flag == 1;
            }
            if (argc >= 24) {
                early = stoi(argv[20]);
                earlyLength = stoi(argv[21]);
                bonus = stoi(argv[22]);
                quota = stoll(argv[23]);
                check(early > 0 && early <= 200000 && earlyLength > 0 &&
                      earlyLength <= 64 && connector > 0 && bonus >= 0 &&
                      bonus <= 20 && quota >= 0 && quota <= 1000000000,
                      "Bad early search parameters");
                for (int i = 24; i < argc; i += 2) {
                    otherWindows.emplace_back(stoi(argv[i]), stoi(argv[i+1]));
                }
            }
        }
        check((axis == 0 || axis == 1) && (side == 1 || side == -1) &&
              -50 <= cut && cut <= 50 && -50 <= center && center <= 50 &&
              0 <= gap && gap <= 5000 && 0 <= width && width <= 100 &&
              -1000 <= allowance && allowance <= 1000 &&
              0 <= extra && extra <= 20 && budget > 0 &&
              0 <= connector && connector <= 64 && 0 <= freeBlack && freeBlack <= 64,
              "Bad search parameters");
    }

    bool focus(int lo, int hi) const {
        for (int k : {0, 1}) if (hi >= begin[k] && lo < end[k]) return true;
        for (auto [a, b] : otherWindows) if (hi >= a && lo < b) return true;
        return false;
    }
};

struct Visit {
    int time, p, in, out;
    int bit() const { return ((out - in + 4) % 4) == 3; }
};
struct Interval { int lo, hi, enter, exit; };
struct Node { int i, layer; };
struct Read { int p, bit, old; };
struct Edit { int lo, from, hi, to, length; };

struct Profile {
    vector<pair<int, Word>> live;
    vector<pair<int, int>> required;
    unordered_map<Word, int> best;
};

struct Solver {
    const Input &goal, &donor;
    Options opt;
    vector<Visit> visits;
    vector<Interval> groups;
    vector<array<vector<Node>, 2>> jumps;
    vector<Node> atPose[4 * cells];
    vector<vector<int>> firstAt;
    vector<Profile> profiles;
    vector<Read> reads;
    vector<Edit> edits;
    Grid state{};                 // 2 denotes an unrestricted color.
    Word known[cells / 64]{}, black[cells / 64]{};
    int price = 0, cap = 0, fixed = 0;
    long long nodes = 0;
    bool solved = false;

    Solver(const Input& g, const Input& d, const Options& o) : goal(g), donor(d), opt(o) {
        trace();
        index();
        if (opt.memo) prepareProfiles();
    }

    int coordinate(int p) const { return opt.axis ? x(p) : y(p); }
    bool inside(int p) const { return opt.side * (opt.axis ? y(p) : x(p)) > opt.cut; }
    int layer(int p) const { return coordinate(p) < opt.center; }
    int shifted(int p, int level) const {
        return p + (level ? 2 : -2) * (opt.axis ? 1 : stride);
    }
    bool near(int p) const {
        int level = opt.center;
        if (opt.axis == 0 && opt.side == 1 && level >= -2) {
            level = clamp(x(donor.pose.p) - 1 - x(p), -2, level);
        }
        return abs(coordinate(p) - level) <= opt.width;
    }
    bool stop() const { return solved || nodes >= opt.budget; }

    void trace() {
        auto b = donor.bit;
        auto h = donor.pose;
        for (int t = 0; t < donor.duration; ++t) {
            auto [p, d] = h;
            check(abs(x(p)) <= 60 && abs(y(p)) <= 60, "Donor exceeds search box");
            h.move(b[p]);
            b[p] ^= 1;
            if (!inside(p)) continue;
            int n = int(visits.size());
            if (!n || visits.back().time + 1 != t) {
                groups.push_back({n, n, t ? layer(p) : -1, -1});
            }
            visits.push_back({t, p, d, h.d});
            groups.back().hi = n;
            if (!inside(h.p)) groups.back().exit = layer(p);
        }
        check(!groups.empty(), "Half contains no departures");
        if (inside(h.p)) {
            int level = layer(h.p);
            check(Pose{shifted(h.p, level), h.d} == goal.pose &&
                  visits.back().time + 1 == donor.duration, "Unexpected final pose");
            groups.back().exit = level;
        }
    }

    void paint(int p, int bit) {
        state[p] = bit;
        Word mask = Word(1) << (p % 64);
        auto& present = known[p / 64];
        auto& mark = black[p / 64];
        present = (present & ~mask) | (bit != 2 ? mask : 0);
        mark = (mark & ~mask) | (bit == 1 ? mask : 0);
    }

    void index() {
        vector<int> first(cells, -1);
        jumps.resize(visits.size());
        firstAt.resize(visits.size());
        for (auto [lo, hi, enter, exit] : groups) {
            check(exit >= 0, "Missing group exit");
            for (int i = lo; i <= hi; ++i) {
                for (int h = 0; h < 2; ++h) {
                    int p = shifted(visits[i].p, h);
                    if (first[p] < 0) first[p] = i;
                    atPose[4 * p + visits[i].in].push_back({i, h});
                    if (!near(p)) continue;
                    for (int t = i - 2; t >= max(lo, i - opt.gap); t -= 2) {
                        if (shifted(visits[t].p, 1 - h) != p) continue;
                        if (t != lo && visits[t].in == visits[i].in) continue;
                        jumps[i][h].push_back({t, 1 - h});
                    }
                }
            }
        }
        cap = opt.allowance;
        for (int p = 0; p < cells; ++p) {
            paint(p, inside(p) && goal.known[p] ? goal.bit[p] : 2);
            if (inside(p)) cap += donor.bit[p];
            price += state[p] == 1;
            if (first[p] < 0) fixed += state[p] == 1;
            else firstAt[first[p]].push_back(p);
        }
    }

    // Optional heuristic. Keep only the best cost per projected color state.
    // Short excursions are provisionally treated as unchanged. Only the final
    // forward replay decides whether a witness is valid.
    void prepareProfiles() {
        profiles.resize(groups.size());
        vector<int> need(cells, -1);
        vector<Word> live(cells / 64);
        for (size_t j = 0; j < groups.size(); ++j) {
            auto [lo, hi, a, b] = groups[j];
            bool variable = a != b || (hi - lo > 40 && opt.extra > 0) ||
                            opt.focus(visits[lo].time, visits[hi].time);
            if (variable || hi - lo > 50) {
                for (int p = 0; p < cells / 64; ++p) {
                    if (live[p]) profiles[j].live.emplace_back(p, live[p]);
                }
                for (int p = 0; p < cells; ++p) {
                    if (opt.checkDemand && need[p] >= 0) {
                        profiles[j].required.emplace_back(p, need[p]);
                    }
                }
            }
            for (int i = lo; i <= hi; ++i) {
                const auto& v = visits[i];
                for (int h = 0; h < 2; ++h) {
                    int p = shifted(v.p, h);
                    live[p / 64] |= Word(1) << (p % 64);
                    if (variable) need[p] = -1;
                    else if (h == a) need[p] = 1 - v.bit();
                    if (opt.connector && opt.focus(v.time, v.time)) {
                        int radius = min(15, opt.connector / 2 + 1);
                        for (int x = -radius; x <= radius; ++x) {
                            for (int y = -radius; y <= radius; ++y) {
                                int q = p + x + y * stride;
                                if (inside(q) && abs(x) + abs(y) <= radius) {
                                    live[q / 64] |= Word(1) << (q % 64);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    bool keep(int j) {
        if (!opt.memo) return true;
        auto& profile = profiles[j];
        for (auto [p, expected] : profile.required) {
            if (state[p] != 2 && state[p] != expected) return false;
        }
        if (profile.live.empty()) return true;
        Word key = 0x2545f4914f6cdd1dULL;
        for (auto [i, mask] : profile.live) {
            key = (key ^ (known[i] & mask)) * 0xbf58476d1ce4e5b9ULL;
            key = (key ^ (black[i] & mask)) * 0x94d049bb133111ebULL;
        }
        auto [it, fresh] = profile.best.emplace(key, price);
        if (!fresh && it->second <= price) return false;
        it->second = price;
        return true;
    }

    // Push one departure in reverse chronology. The required post-color was
    // checked by the caller. Its only possible pre-color is the turn bit.
    void push(int p, int bit) {
        reads.push_back({p, bit, state[p]});
        price += bit - (state[p] == 1);
        paint(p, bit);
    }
    void restore(size_t size) {
        while (reads.size() > size) {
            auto [p, bit, old] = reads.back();
            reads.pop_back();
            price += (old == 1) - bit;
            paint(p, old);
        }
    }

    int nowFixed(int lo, int hi) const {
        int n = 0;
        for (int i = lo; i <= hi; ++i) {
            for (int p : firstAt[i]) n += state[p] == 1;
        }
        return n;
    }

    // A free starting pose permits a cut in the first excursion.
    void save(int offset, int level) {
        if (price > cap || solved) return;
        auto v = visits[offset];
        Pose start{shifted(v.p, level), v.in};
        Grid b{};
        for (int p = 0; p < cells; ++p) b[p] = state[p] == 1;
        int cursor = int(reads.size());
        for (auto [lo, hi, enter, exit] : groups) {
            Pose h = start;
            if (enter >= 0) h = {shifted(visits[lo].p, enter), visits[lo].in};
            auto last = visits[hi];
            Pose target{shifted(last.p, exit) + step[last.out], last.out};
            while (!(h == target)) {
                check(cursor > 0, "Ran out of witness steps");
                auto [p, bit, old] = reads[--cursor];
                check(p == h.p && inside(p) && b[p] == bit, "Bad witness step");
                h.move(bit);
                b[p] ^= 1;
            }
        }
        check(!cursor, "Unexpected trailing steps");
        for (int p = 0; p < cells; ++p) {
            if (inside(p) && goal.known[p]) check(b[p] == goal.bit[p], "Bad final color");
        }
        int delay = int(reads.size()) - int(visits.size());
        ofstream out(opt.output + ".half"), plan(opt.output + ".plan");
        out << opt.cut << ' ' << opt.center << ' ' << x(start.p) << ' ' << y(start.p)
            << ' ' << start.d << ' ' << delay << ' ' << price << '\n';
        for (int p = 0; p < cells; ++p) {
            if (state[p] == 1) out << x(p) << ' ' << y(p) << '\n';
        }
        plan << opt.axis << ' ' << opt.side << ' ' << opt.cut << ' ' << opt.center
             << ' ' << v.time << ' ' << level << '\n';
        for (auto it = edits.rbegin(); it != edits.rend(); ++it) {
            plan << visits[it->lo].time << ' ' << it->from << ' '
                 << visits[it->hi].time << ' ' << it->to << ' ' << it->length << '\n';
        }
        out.close();
        plan.close();
        check(out.good() && plan.good(), "Cannot write result");
        cout << opt.output << " marks " << price << " delay " << delay
             << " edits " << edits.size() << " nodes " << nodes << '\n';
        solved = true;
    }

    void complete(int j, int locked) {
        if (!keep(j)) return;
        if (!j) {
            if (groups[0].enter >= 0) save(0, groups[0].enter);
            return;
        }
        auto g = groups[j - 1];
        int allowance = opt.extra + (g.enter != g.exit);
        if (visits[g.hi].time < opt.early && g.hi - g.lo > 200) allowance += opt.bonus;
        auto saved = opt.budget;
        if (opt.quota && g.hi - g.lo > 250 && opt.focus(visits[g.lo].time, visits[g.hi].time)) {
            opt.budget = min(opt.budget, nodes + opt.quota);
        }
        visit(j - 1, g.hi, g.exit, allowance, locked);
        opt.budget = saved;
    }

    void splice(int j, int i, int level, int remaining, int t, int before, int length, int locked) {
        auto g = groups[j];
        edits.push_back({t, before, i, level, length});
        if (!j && g.enter < 0 && price <= cap) save(t, before);
        if (t > g.lo) visit(j, t - 1, before, remaining - 1, locked);
        else complete(j, locked);
        edits.pop_back();
    }

    // Replace [t,i] by a short walk whose last move is already prescribed.
    // At a known site only one predecessor turn is possible. At a free site
    // try white first, then black while the branch budget permits.
    void connect(int j, int i, int level, int remaining, int p, int d, int depth, int freedom) {
        if (stop() || !inside(p) || abs(x(p)) > 58 || abs(y(p)) > 58) return;
        ++nodes;
        auto g = groups[j];
        int old = state[p];
        for (int bit : {0, 1}) {
            if (old == bit) continue;
            if (!depth && bit == visits[i].bit()) continue;
            if (depth && old == 2 && bit && freedom <= 0) continue;
            int heading = (d + 3 + 2 * bit) % 4;
            push(p, bit);
            if (depth) {
                auto& options = atPose[4 * p + heading];
                for (auto it = options.rbegin(); it != options.rend(); ++it) {
                    auto [t, u] = *it;
                    if (t > i) continue;
                    if (t < max(g.lo, i - opt.gap)) break;
                    if ((t == g.lo || remaining <= 1) && g.enter >= 0 && u != g.enter) continue;
                    splice(j, i, level, remaining, t, u, depth + 1, 0);
                    if (stop()) break;
                }
            }
            int limit = visits[i].time < opt.early ? opt.earlyLength : opt.connector;
            if (depth + 1 < limit) {
                connect(j, i, level, remaining, p - step[heading], heading,
                        depth + 1, freedom - (old == 2 && bit));
            }
            restore(reads.size() - 1);
            if (stop()) return;
        }
    }

    void visit(int j, int i, int level, int remaining, int locked) {
        if (stop()) return;
        ++nodes;
        auto g = groups[j];
        size_t before = reads.size();
        for (; i >= g.lo; --i) {
            if (!opt.connector && locked > cap) break;
            if ((i == g.lo || !remaining) && g.enter >= 0 && g.enter != level) break;
            auto v = visits[i];
            int p = shifted(v.p, level), old = state[p];
            // In the extended search, try to keep the donor turn when it is
            // free. Spend work on longer early connectors at forced conflicts.
            bool connector = opt.connector && opt.focus(v.time, v.time) && near(p);
            bool prefer = opt.early && old == 2 && remaining > 0 &&
                          (!jumps[i][level].empty() || connector);
            if (prefer) {
                push(p, v.bit());
                if (!j && g.enter < 0 && price <= cap) save(i, level);
                if (i > g.lo) visit(j, i - 1, level, remaining, 0);
                else complete(j, 0);
                restore(reads.size() - 1);
                if (stop()) break;
            }
            if (remaining > 0) {
                for (auto [t, u] : jumps[i][level]) {
                    if ((t == g.lo || remaining == 1) && g.enter >= 0 && u != g.enter) continue;
                    int bit = ((v.out - visits[t].in + 4) % 4) == 3;
                    if (old == bit) continue;
                    push(p, bit);
                    int total = opt.connector ? 0 : locked + nowFixed(t, i);
                    splice(j, i, level, remaining, t, u, 1, total);
                    restore(reads.size() - 1);
                    if (stop()) break;
                }
                if (connector && (old == v.bit() || (old == 2 && (opt.allowFree || v.time >= opt.early)))) {
                    connect(j, i, level, remaining, p, v.out, 0, opt.freeBlack);
                }
            }
            if (prefer || stop() || old == v.bit()) break;
            push(p, v.bit());
            if (!j && g.enter < 0 && price <= cap) save(i, level);
            if (!opt.connector) locked += nowFixed(i, i);
            if (i == g.lo) complete(j, locked);
        }
        restore(before);
    }

    bool run() {
        auto g = groups.back();
        visit(int(groups.size()) - 1, g.hi, g.exit, opt.extra + (g.enter != g.exit), fixed);
        if (!solved) cerr << "No witness in " << nodes << " search nodes\n";
        return solved;
    }
};
}  // namespace

int main(int argc, char** argv) try {
    Options options(argc, argv);
    Input goal(argv[1], true), donor(argv[2], false);
    auto solver = std::make_unique<Solver>(goal, donor, options);
    return solver->run() ? 0 : 1;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
