"""Build and check positive controls directly from the ce126 input."""

import subprocess
import sys
import tempfile
from pathlib import Path


def read(path):
    header, *lines = Path(path).read_text(encoding="ascii").splitlines()
    t, x, y, d, n = map(int, header.split())
    points = {tuple(map(int, row.split())) for row in lines}
    assert len(points) == len(lines) == n
    return t, (x, y, d), points


def write(path, t, h, points):
    with path.open("w", encoding="ascii") as f:
        print(t, *h, len(points), file=f)
        for p in sorted(points):
            print(*p, file=f)


def run(h, board, n):
    x, y, d = h
    b = set(board)
    sites = set()
    colors = []
    for _ in range(n):
        point = x, y
        c = point in b
        sites.add(point)
        colors.append(int(c))
        d = (d + 1 - 2 * c) % 4
        b.symmetric_difference_update({point})
        x += (0, 1, 0, -1)[d]
        y += (1, 0, -1, 0)[d]
    return (x, y, d), b, sites, colors


def main(exe, ref, seed, tmp):
    def check(name, h, b, t, limit, next_lap=False):
        src = tmp / (name + ".in")
        out = tmp / (name + ".hit")
        write(src, t, h, b)
        cmd = [exe, ref, str(src), str(limit), str(out)]
        if next_lap:
            cmd.append("--next-lap")
        line = subprocess.run(
            cmd, text=True, capture_output=True, check=True
        ).stdout.strip()
        print(name, line)
        if not out.exists():
            assert line.startswith("NO IMPROVEMENT")
            return None
        fields = line.split()
        assert fields[0] == "IMPROVEMENT"
        cut, length = int(fields[4]), int(fields[6])
        result = read(out)
        new_t, pose, board = result
        assert len(board) < len(b)
        assert 0 <= cut <= t and 0 <= length <= limit and new_t == t + length - cut
        # The built-in C++ replay checks the full future via projection.
        # Compare an additional 30,000 turns directly in Python.
        old_end, _, _, old_word = run(h, b, t + 30000)
        new_end, _, _, new_word = run(pose, board, new_t + 30000)
        assert old_word[cut:] == new_word[length:] and old_end == new_end
        return result, cut, length

    t, h, b = read(seed)
    assert t == 23405 and h == (18, -3, 1) and len(b) == 126
    q, g, _, _ = run(h, b, 1)
    assert len(g) == 127
    assert check("after-one-0", q, g, t - 1, 0) is None
    assert check("after-one-1", q, g, t - 1, 1) == ((t, h, b), 0, 1)

    # The old trajectory reads a black cell at index 41 which is then
    # never used again. Reverse the incoming heading and make it white.
    # The new outgoing pose is unchanged.
    horizon = sum(2616 + 128 * j for j in range(20))
    q, g, _, _ = run(h, b, 41)
    _, _, sites, _ = run(q, g, t - 41 + horizon)
    assert q == (16, 4, 0) and q[:2] in g
    alt = (g & sites) - {q[:2]}
    assert len(alt) == 136
    result, cut, length = check("mixed", (16, 4, 2), alt, t - 41, 26)
    assert cut == 15 and length == 21 and len(result[2]) == 135

    # At offset 89 of the regular (2,0) lap, a two-step startup
    # realizes the known sharp 762-cell bound.
    p, r, _, _ = run(h, b, t + 89)
    _, _, sites, _ = run(p, r, horizon - 89)
    phase = r & sites
    assert len(phase) == 763
    assert check("phase-one", p, phase, 2616 - 89, 1, True) is None
    result, cut, length = check("phase-two", p, phase, 2616 - 89, 2, True)
    time, start, s = result
    assert cut == 0 and length == 2 and time == 2616 - 89 + 2 and len(s) == 762
    head, end, _, turns = run(start, s, 2)
    assert head == p and turns == [0, 0] and end & sites == phase


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all controls execute")
    with tempfile.TemporaryDirectory() as folder:
        main(*sys.argv[1:], Path(folder))
