"""Discover one-mark ray certificates from direct traces."""

from collections import defaultdict
from pathlib import Path

DIR = ((0, 1), (1, 0), (0, -1), (-1, 0))
V = (-2, -2)


def shift(p, n, w=V):
    return p[0] + n * w[0], p[1] + n * w[1]


def line(p, w=V):
    return p[0] % 2, (p[0] * w[0] - p[1] * w[1]) // 2


def level(p, w=V):
    return ((p[0] * w[0]) // 2) // 2


def primitive(s):
    return s not in (s + s)[1:-1]


def trace(z, cap=400000):
    B = set() if z is None else {z}
    P = []
    C = bytearray()
    D = bytearray()
    x = y = d = 0
    for t in range(1, cap + 1):
        p = x, y
        c = int(p in B)
        P.append(p)
        D.append(d)
        C.append(c)
        if c:
            B.remove(p)
        else:
            B.add(p)
        d = (d + 1 + 2 * c) % 4
        x += DIR[d][0]
        y += DIR[d][1]
        if t < 208 or t % 104 or d != D[-104] or C[-104:] != C[-208:-104]:
            continue
        w = x - P[-104][0], y - P[-104][1]
        if abs(w[0]) != 2 or abs(w[1]) != 2:
            continue
        S = B.copy()
        rear = {}
        for q in P[-104:]:
            S.symmetric_difference_update((q,))
            r = line(q, w)
            rear[r] = min(rear.get(r, 10**6), level(q, w))
        if any(
            level(q, w) > rear.get(line(q, w), 10**6)
            for q in B ^ {shift(q, 1, w) for q in S}
        ):
            continue
        return P, D, C, w
    raise ValueError(z)


def reverse_run(P, D, C, start):
    best = length = 0
    begin = -1
    for t in range(start, len(P) - 208):
        if P[t + 104] == shift(P[t], -1) and D[t + 104] == D[t] and C[t + 104] == C[t]:
            length += 1
            if length > best:
                best = length
                begin = t + 1 - length
        else:
            length = 0
    return begin, best + 104 if best else 0


def gap(A, B, C, H, w, fixed):
    # A stays fixed. C moves by v. B lists the repeated blocks at index 0.
    # Infinity denotes the permanent highway copies after the sample.
    INF = 10**6
    l = defaultdict(lambda: -INF)
    u = defaultdict(lambda: INF)
    for p in A:
        l[line(p)] = max(l[line(p)], level(p) + 1)
    for p in B:
        l[line(p)] = max(l[line(p)], level(p))
    for p in C:
        u[line(p)] = min(u[line(p)], level(p))
    if w == V and fixed:
        return -INF
    if w == (-V[0], -V[1]) and not fixed:
        return -INF
    S = sorted((u if fixed else l))
    if not S:
        return INF
    low = min(x[1] for x in S)
    high = max(x[1] for x in S)
    for q in H:
        delta = line(shift(q, 1, w))[1] - line(q)[1]
        p = q
        while True:
            r = line(p)
            if fixed:
                l[r] = max(l[r], level(p) + 1)
            else:
                u[r] = min(u[r], level(p))
            if not delta or (delta > 0 and r[1] > high) or (delta < 0 and r[1] < low):
                break
            p = shift(p, 1, w)
    return min((u[r] - l[r] for r in set(l) & set(u)), default=INF)


def trial(z, n, verbose=False):
    m = shift(z, n)
    P, D, C, w = trace(m)
    s = len(P) - 104
    k = T + 104 * n
    if k > s or P[: T + 104] != P0[: T + 104]:
        return []
    assert C[-104:] in (C0[-104:] * 2)
    options = []

    def test(start=None, count=0):
        # count is the number of repeated reverse blocks. Forward blocks
        # before them remain part of A.
        back = start is not None
        h = count if back else n
        end = start if back else s
        A = set(P[: k - 104 * h])
        fixed = set(P[start + 104 * h : s]) if back else set()
        B = set(P[k - 104 * h : k - 104 * h + 104])
        if back:
            B.update(P[start + 104 * (h - 1) : start + 104 * h])
        C = set(P[k:end])
        C.add(m)
        C.update(shift(p, h) for p in B)
        g = gap(A | fixed, B, C, P[s:], w, back)
        info = (g, h, end, s, w)
        if verbose:
            print("option", info)
        options.append(info)

    test()
    a, b = reverse_run(P, D, C, k)
    if b >= 208:
        if verbose:
            print("reverse", a, b)
        # The repeated segment has to move exactly -v once per block.
        for h in [min(n, b // 104)]:
            for r in sorted({a, a + (b - 104 * h) // 2, a + b - 104 * h}):
                test(r, h)
    return sorted(options, reverse=True)


P0, D0, C0, w0 = trace(None)
assert w0 == V
T = len(P0) - 104
Z = {}
for p in P0[T:]:
    if line(p) not in Z or level(p) > level(Z[line(p)]):
        Z[line(p)] = p
if __name__ == "__main__":
    print("blank", T, V, len(Z), len(set(P0)), primitive(C0[-104:]), flush=True)
    marks = set(P0)
    rows = []
    for i, z in enumerate(Z.values(), 1):
        opts = trial(z, 44)
        g, h, end, s, w = opts[0]
        n = 45 - g if g <= 44 else 1
        if n > 60:
            print("bad", z, opts, flush=True)
            trial(z, 44, True)
            continue
        final = trial(z, n)
        while n < 50 and (not final or final[0][0] <= 0):
            n += 1
            final = trial(z, n)
        assert final and final[0][0] > 0
        g2, h2, e2, s2, w2 = final[0]
        print(i, z, "forecast", g, h, "actual", n, g2, h2, e2, s2, w2, flush=True)
        marks.update(shift(z, q) for q in range(n))
        rows.append((*z, n, h2, e2, s2, *w2))
    print("finite", len(marks))
    Path("rays.txt").write_text("".join(" ".join(map(str, r)) + "\n" for r in rows))
