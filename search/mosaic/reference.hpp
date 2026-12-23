#pragma once
// Common input validation, dynamics and reference footprint.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
namespace {
constexpr int W = 256, M = W * W, O = 128 * W + 128;
constexpr int step[4] = {W, 1, -W, -1};
int x(int p) { return (p % W) - 128; }
int y(int p) { return (p / W) - 128; }
int site(int a, int b) { return O + a + W * b; }
void ensure(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}
int partner(int p) { return p + (x(p) < 0 ? 2 : -2) + W * (y(p) < 0 ? 2 : -2); }
using Grid = array<uint8_t, M>;
struct Head {
    int p, d;
    void move(int c) {
        d = (d + 1 + 2 * c) & 3;
        p += step[d];
    }
    bool operator==(const Head &) const = default;
};
struct Seed {
    Grid b{};
    Head start{};
    int n = 0, t = 0;
};
Seed readSeed(string path) {
    ifstream in(path);
    Seed s;
    int a = 0, b = 0;
    auto valid = [](int v) { return v >= -60 && v <= 60; };
    in >> s.t >> a >> b >> s.start.d >> s.n;
    ensure(!in.fail() && s.start.d >= 0 && s.start.d < 4 && valid(a) && valid(b), "bad start");
    s.start.p = site(a, b);
    ensure(s.t > 0 && s.t < 1000000 && s.n > 0 && s.n < 10000, "bad input size");
    for (int i = 0; i < s.n; i++) {
        in >> a >> b;
        ensure(!in.fail() && valid(a) && valid(b), "bad site");
        int p = site(a, b);
        ensure(!s.b[p], "duplicate site");
        s.b[p] = 1;
    }
    string extra;
    ensure(!(in >> extra), "unexpected fields");
    return s;
}
struct Goal {
    Grid color{}, required{};
    Head end{};
    int radius = 999;
};
Goal buildGoal(string path, int k) {
    ensure(k >= 0 && k <= 10, "lap must be 0 to 10");
    ifstream f(path);
    string row;
    Grid board{}, first{};
    int n = 0;
    for (int i = 0; i < 86; i++) {
        f >> row;
        ensure(row.size() == 78, "reference width");
        for (int j = 0; j < 78; j++) {
            ensure(row[j] == 'X' || row[j] == '.', "reference character");
            if (row[j] == 'X') {
                board[site(j - 38, 46 - i)] = 1;
                n++;
            }
        }
    }
    ensure(n == 741 && !(f >> row), "reference size");
    Head h{site(-8, 40), 0};
    Goal goal;
    for (int i = 0; i <= k; i++) {
        ensure(h == Head{site(-8 - 2 * i, 40 + 2 * i), 0}, "reference lap origin");
        if (i == k) {
            goal.color = board;
            goal.end = h;
            if (k)
                break;
        }
        for (int j = 0; j < 2488 + 128 * i; j++) {
            ensure(abs(x(h.p)) < 120 && abs(y(h.p)) < 120, "reference left work area");
            if (i == 0)
                first[h.p] = 1;
            int c = board[h.p];
            board[h.p] ^= 1;
            h.move(c);
        }
    }
    for (int p = 0; p < M; p++) {
        if (first[p])
            goal.radius = min(goal.radius, max(abs(x(p)), abs(y(p))));
        int q = p;
        for (int i = 0; i < k; i++)
            q = partner(q);
        // All starting coordinates in [-128,127] enter [-2,1] in <=64 steps.
        // On this box the partner has period two.
        for (int i = 0; i < 67; i++) {
            goal.required[p] |= first[q];
            q = partner(q);
        }
    }
    return goal;
}
} // namespace
namespace {
Goal makeGoal(string path, int k) {
    if (k < 100)
        return buildGoal(path, k);
    int kx = k / 100, ky = k % 100;
    ensure(kx <= 8 && ky <= 8, "unsupported rectangular target");
    Goal base = buildGoal(path, 0), g;
    g.end = {site(-8 - 2 * kx, 40 + 2 * ky), 0};
    for (int p = 0; p < M; p++) {
        int a = x(p), b = y(p);
        for (int j = 0; j < kx; j++)
            a += a < 0 ? 2 : -2;
        for (int j = 0; j < ky; j++)
            b += b < 0 ? 2 : -2;
        int q = site(a, b);
        g.required[p] = base.required[q];
        g.color[p] = base.color[q];
    }
    return g;
}
string fields(int k) {
    if (k < 100)
        return "\"k\":" + to_string(k);
    return "\"kx\":" + to_string(k / 100) + ",\"ky\":" + to_string(k % 100);
}
} // namespace
