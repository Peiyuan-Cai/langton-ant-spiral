"""Local truth tables for a weighted growth estimate on any interval.

No reference seed is needed. An entry p: v bounds the future weighted
gain, provided p is an observed suffix of the past. A word may satisfy
several entries. Taking a minimum over matching entries is sound.
"""
from itertools import product

CAP = {
    "": 20, "L": 20, "R": 17, "LR": 17, "RL": 16, "RR": 14, "LRR": 14,
    "RLL": 14, "RLR": 15, "RRR": 11, "LRRR": 11, "RLLR": 11, "RLRR": 12,
    "RRRR": 8, "RLLRR": 8, "RLRRR": 9, "RLLRRR": 5, "RLRRRR": 6,
    "RLLRRRR": 2, "RLRRRRL": 12, "RLLRRRRL": 8, "RLRRRRLR": 9,
    "RLRRRRLRR": 8, "RLRRRRLRRR": 3, "RLRRRRLRRRR": 0, "RLRRRRLRRRRL": 0,
}
MOVES = [(0, 1), (1, 0), (0, -1), (-1, 0)]
CROSS = [(0, 0)] + MOVES


def near(p):
    return tuple((p[0] + x, p[1] + y) for x, y in CROSS)


def simulate(past, word):
    """Force the colours on all sites observed in the two pieces."""
    x, y, heading = 0, 0, 0
    now, init = {}, {}
    for i, c in enumerate(past + word):
        p = x, y
        expected = int(c == "L")
        if now.setdefault(p, expected) != expected:
            return None
        if i >= len(past):
            init.setdefault(p, now[p])
        now[p] ^= 1
        heading = (heading + 1 - 2*expected) % 4
        u, v = MOVES[heading]
        x, y = x+u, y+v
    # Cells last visited before this interval stay unchanged.
    for p in now:
        init.setdefault(p, now[p])
    return init, now


def local_gain(center, start, end):
    cells = near(center)
    unknown = [z for z in cells if z not in start]

    def isolated(board):
        return int([board[z] for z in cells] == [1, 0, 0, 0, 0])

    values = []
    for assignment in product((0, 1), repeat=len(unknown)):
        context = dict(zip(unknown, assignment))
        values.append(isolated(end | context) - isolated(start | context))
    return max(values)


def check(table=CAP, depth=11):
    stats = dict(rejected=0, stopped=0, continued=0, depth=0)

    def visit(past, word):
        stats["depth"] = max(stats["depth"], len(word))
        result = simulate(past, word)
        if result is None:
            stats["rejected"] += 1
            return
        start, end = result
        affected = {q for p in start if start[p] != end[p] for q in near(p)}
        change = sum(local_gain(z, start, end) for z in affected)
        score = 3*word.count("R") - 8*word.count("L") + 2*change
        if score > table[past]:
            raise ValueError(("Uncovered finite endpoint", past, word, score))
        suffix = min(value for s, value in table.items() if (past + word).endswith(s))
        if score + suffix <= table[past]:
            stats["stopped"] += 1
            return
        if len(word) >= depth:
            raise ValueError(("Incomplete transition", past, word, score, suffix))
        stats["continued"] += 1
        for c in "RL":
            visit(past, word + c)

    if "" not in table or min(table.values()) < 0:
        raise ValueError("Missing empty word or negative cap")
    for past in table:
        for c in "RL":
            visit(past, c)
    return stats


if __name__ == "__main__":
    print(len(CAP), "suffix bounds", check())
