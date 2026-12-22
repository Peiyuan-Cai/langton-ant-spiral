"""Exact bounded startups for all legal signed rectangular spiral laps.

Compile rect_delay.cpp once, then pass its path via --solver.
See RECT_DELAY.md for the scope and proof of the reduction.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import subprocess

from rect_examples import Examples, demand, entrance, expand, pull
from startup import BOARD, FORBIDDEN, check, check_growth, partner, undo


def automaton():
    # Read actual turns in reverse. Each of the three exclusions is palindromic.
    check(all(s == s[::-1] for s in FORBIDDEN), "reverse exclusions changed")
    states = sorted({w[:k] for w in FORBIDDEN for k in range(len(w))})
    check(len(states) == 20 and states[0] == "", "wrong machine")
    for state in states:
        for letter in "RL":
            pattern = state + letter
            if pattern.endswith(FORBIDDEN):
                yield -1
            else:
                nxt = max((s for s in states if pattern.endswith(s)), key=len)
                yield states.index(nxt)


def possible_pairs(budget):
    # Any improvement on the known 475-cell witness has N <= 474.
    for total in range(max(0, (budget - 2)//32) + 1):
        for a in range(total+1):
            yield -8+a, -8+(total-a)


def terminal(calc, x, y, budget, future):
    word, trace, u, v = calc.prefix(x, y)
    first = calc.word(x, y)
    check(word.startswith(first), "wrong lap")
    target = expand(calc.grid, u, v)
    check(len(target) == 741 + 16*(u+v), "wrong terminal count")
    # Include every recorded step, every terminal mark and every possible
    # predecessor site. The unbounded white pattern needs no global cutoff.
    radius = 1 + max(max(abs(i) for q in target for i in q),
                     max(abs(i) for (q, _), _ in trace for i in q),
                     budget + max(abs(i) for (q, _), _ in trace[:len(first)] for i in q))
    width = 2*radius + 1
    xs = [pull(i, u) for i in range(-radius, radius+1)]
    ys = [pull(i, v) for i in range(-radius, radius+1)]
    mask = bytearray(ord("0") if future((a, b)) else ord("?") for b in ys for a in xs)

    def index(q):
        return width*(radius+q[1]) + radius + q[0]

    for q in target:
        j = index(q)
        check(mask[j] == ord("0"), "missing future read at terminal mark")
        mask[j] = ord("1")

    for (q, _), turn in reversed(trace[len(first):]):
        j = index(q)
        before = ord("1") if turn == "L" else ord("0")
        check(mask[j] != before, "wrong future requirement")
        mask[j] = before
    check(mask.count(b"1") == 773 + 16*(x+y), "wrong post-lap count")
    check(trace[len(first)][0] == entrance(x+1, y+1), "wrong post-lap pose")
    return f"{x} {y} {radius} {first} {mask.decode('ascii')}"


def request(calc, budget, pairs):
    @lru_cache(None)
    def future(q):
        if q in calc.footprint:
            return True
        if all(-2 <= i <= 1 for i in q):
            return partner(q) in calc.footprint
        return future(partner(q))

    lines = [f"{budget} {len(pairs)}", " ".join(map(str, automaton()))]
    lines.extend(terminal(calc, x, y, budget, future) for x, y in pairs)
    return "\n".join(lines) + "\n"


def replay(calc, row):
    delay, count, x, y, phase, prior = row
    word, trace, u, v = calc.prefix(x, y)
    check(0 <= phase < len(calc.word(x, y)), "invalid phase")
    check(len(prior) == delay and not (set(prior) - set("RL")), "wrong startup")
    pose = trace[phase][0]
    marks = demand(expand(calc.grid, u, v), trace[phase:])
    for turn in reversed(prior):
        pose = undo(pose, turn)
        if turn == "L":
            check(pose[0] not in marks, "forbidden undo of L")
            marks.add(pose[0])
        else:
            marks.discard(pose[0])
    check(len(marks) == count, "wrong witness count")
    return calc.check_join(marks, pose, prior + word[phase:], u, v)


def run(calc, budget, solver, examples):
    check(0 <= budget <= 96, "budget must be between 0 and 96")
    pairs = list(possible_pairs(budget))
    out = subprocess.run([solver.resolve()], input=request(calc, budget, pairs),
                         text=True, stdout=subprocess.PIPE, check=True)
    last_delay, last_count = -1, 476
    print("delay count  x  y phase startup")
    for line in out.stdout.splitlines():
        d, n, x, y, j, w = line.split()
        d, n, x, y, j = map(int, (d, n, x, y, j))
        check((x, y) in pairs, "unexpected signed pair")
        check(last_delay < d <= budget and n < last_count, "unordered improvements")
        check(last_delay >= 0 or (d, n) == (0, 475), "missing immediate witness")
        check(2*n+d >= 1462+32*(x+y), "violated sharp lower bound")
        data = replay(calc, (d, n, x, y, j, "" if w == "-" else w))
        print(f"{d:5} {n:5} {x:2} {y:2} {j:5} {w}")
        if examples:
            examples.mkdir(parents=True, exist_ok=True)
            file = examples / f"signed-{d}-{n}.json"
            file.write_text(json.dumps(data)+"\n", encoding="utf-8")
        last_delay, last_count = d, n
    check(last_delay >= 0, "no results")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--solver", type=Path, required=True)
    ap.add_argument("--board", type=Path, default=BOARD)
    ap.add_argument("--budget", type=int, default=64)
    ap.add_argument("--examples", type=Path)
    args = ap.parse_args()
    check_growth()
    run(Examples(args.board, cover=True), args.budget, args.solver, args.examples)
