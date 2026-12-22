"""Render paper-frame seed data as a closed, kernel-checked Lean certificate.

Usage: python3 make_input.py board.json [--check]
Only standard Python libraries are needed. Python produces the masks as hints.
Lean checks them against the explicit input and does the proof from scratch.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "SmallSeed/Input.lean"
ORIGIN = (-8, 40)
DIRECTIONS = ((0, 1), (1, 0), (0, -1), (-1, 0))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def point(p):
    check(isinstance(p, list) and len(p) == 2 and all(type(v) is int for v in p),
          f"Expected a pair of integers, got {p!r}")
    return tuple(p)


def bit_index(p):
    x, y = p
    check(abs(x) <= 64 and abs(y) <= 64,
          f"Point {p} exceeds the certified 129 by 129 finite buffer")
    return 129 * (y + 64) + (x + 64)


def mask(points):
    return hex(sum(1 << bit_index(p) for p in points))


def drive(black, pos, direction, steps):
    now = set(black)
    footprint = set()
    for _ in range(steps):
        bit_index(pos)
        footprint.add(pos)
        direction = (direction + (-1 if pos in now else 1)) % 4
        now.symmetric_difference_update({pos})
        dx, dy = DIRECTIONS[direction]
        pos = (pos[0] + dx, pos[1] + dy)
    return now, pos, direction, footprint


def reference():
    grid = (ROOT / "Corner/Grid.lean").read_text(encoding="utf-8")
    rows = re.findall(r'"([.X]{78})"', grid)
    board = {(j - 38, 46 - i) for i, row in enumerate(rows)
             for j, c in enumerate(row) if c == "X"}
    check(len(rows) == 86 and len(board) == 741, "Bad reference grid")
    end, pos, heading, visits = drive(board, ORIGIN, 0, 2488)
    check((len(end), pos, heading, len(visits)) == (873, (-10, 42), 0, 1277),
          "Unexpected reference lap")
    return board, visits


def close(delta):
    guard = set()
    for x, y in delta:
        while (x, y) not in guard:
            guard.add((x, y))
            x += 2 if x < 0 else -2
            y += 2 if y < 0 else -2
    return guard


def chain(names):
    term = names[-1]
    for name in reversed(names[:-1]):
        term = f"(chain {name} {term})"
    return term


def segments(name, black, pos, heading, steps, cutoff=None, flat=False):
    """Break a long replay at verified checkpoints to reduce kernel peak memory."""
    initial = name == "ant"
    pending = set(black) if initial else set()
    start_args = ("candidate.start.beginPose candidate.before candidate.before"
                  if initial else "origin Buffer.referenceMask 0")
    size = 2048 if flat else 4096
    bounds = sorted(set(range(size, steps, size)) | {steps} |
                    ({cutoff} if cutoff is not None and cutoff > 0 else set()))
    decls = []
    checks = []
    names = []
    partial = None
    time = 0
    for j, t in enumerate(bounds):
        proof = "by decide +kernel"
        if flat:
            proof = (f"by\n  apply Fast.sound (p:={bit_index(pos)}) (d:={heading})\n"
                     "  decide +kernel")
        black, pos, heading, sites = drive(black, pos, heading, t - time)
        pending -= sites
        segment = f"{name}{j}"
        names.append(segment)
        if t == steps:
            mid, board, unseen = (("candidate.arrival", "candidate.after", "candidate.unread")
                                  if initial else ("candidate.arrival", "candidate.refEnd", "0"))
        else:
            mid = f"({pos}, {DIRECTIONS[heading]})"
            board, unseen = f"{segment}Board", f"{segment}Pending"
            decls.append(f"def {board} : Nat := {mask(black)}")
            decls.append(f"def {unseen} : Nat := {mask(pending)}")
        checks.append((t-time, f"theorem {segment} : drive {t-time} {start_args} =\n"
                     f"    some ({mid}, {board}, {unseen}) := {proof}\n"))
        if cutoff == t:
            check(not pending, "Unseen initial black site at coverage checkpoint")
            partial = chain(names)
        start_args = f"{mid} {board} {unseen}"
        time = t
    return "\n".join(decls), checks, chain(names), partial


def coverage_time(black, start, direction, steps):
    pending = set(black)
    current = set(black)
    pos = start
    for t in range(steps):
        pending.discard(pos)
        if not pending:
            return t + 1
        direction = (direction + (-1 if pos in current else 1)) % 4
        current.symmetric_difference_update({pos})
        dx, dy = DIRECTIONS[direction]
        pos = (pos[0] + dx, pos[1] + dy)
    return None


def render(cells, start, heading, delay, k, *, flat=False):
    n = len(cells)
    src = sorted(cells)
    check(len(set(cells)) == n, "Repeated black cells")
    check(type(heading) is int and 0 <= heading <= 3, "Expected heading 0,1,2,3")
    check(type(delay) is int and delay >= 0, "Expected nonnegative integer steps")
    check(type(k) is int and k >= 0, "Expected nonnegative integer lap index")
    before = mask(src)
    end, pos, d, visits = drive(src, start, heading, delay)
    reference_board, footprint = reference()
    clock = 64*k*k + 2424*k
    ref_end, ref_pos, ref_d, _ = drive(reference_board, ORIGIN, 0, clock)
    check((pos, d) == (ref_pos, ref_d), f"Wrong reference pose: got {pos} heading {d}")
    delta = end ^ ref_end
    projected = delta
    for _ in range(k):
        projected = {(x + (2 if x < 0 else -2), y + (2 if y < 0 else -2))
                     for x, y in projected}
    guard = close(projected)
    check(guard.isdisjoint(footprint), "The guard meets a lap-0 visit")
    payload = {"black": src, "pos": start, "dir": "NESW"[heading]}
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True,
                                       separators=(",", ":")).encode()).hexdigest()
    rows = [", ".join(map(str, src[i:i+6])) for i in range(0, n, 6)]
    pts = ",\n    ".join(rows)
    print(f"black={n} start={start} heading={heading} steps={delay} "
          f"k={k} clock={clock} delta={len(delta)} image={len(projected)} "
          f"guard={len(guard)} hits=0")
    print(f"initial state sha256:{digest}")
    cutoff = coverage_time(src, start, heading, delay)
    ants, moves, replay, partial = segments("ant", src, start, heading, delay, cutoff, flat)
    refs, ref_moves, ref_replay, _ = segments("ref", reference_board, ORIGIN, 0, clock, flat=flat)
    if partial is None:
        lower = ""
    else:
        print(f"all initial black cells read within {cutoff} steps")
        lower = f"""
/-- Conditional optimality for this exact turn prefix, with the head normalized.
This places no restriction on the size of a seed with a different prefix. -/
theorem prefix_bound (B : Finset Cell)
    (same : ∀ j < {cutoff}, turn (run candidate.board j) = turn (run B j)) :
    {n} ≤ B.card :=
  verified.prefix_bound (n:={cutoff}) {partial} same

#print axioms prefix_bound
"""
    witness = f"""import SmallSeed.Prefix

/-!
Generated by make_input.py. No dependence on Python for proof checking.
Paper-frame coordinates, east x and north y. Directions N=0, E=1, S=2, W=3.
Initial state sha256:{digest}
-/
namespace SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

def candidate : Data where
  input := [
    {pts}]
  start := ⟨{start}, {heading}⟩
  delay := {delay}
  before := {before}
  after := {mask(end)}
  unread := {mask(set(src) - visits)}
  lapNo := {k}
  arrival := ({pos}, {DIRECTIONS[d]})
  refEnd := {mask(ref_end)}
  defects := {mask(delta)}
  guard := {mask(guard)}

{ants}
{refs}

end SmallSeed
"""
    # Each segment starts and ends at a named checkpoint. Independent
    # kernel jobs can check several segments at once on a multicore host.
    sections = ["ReplayA", "ReplayB", "ReplayC", "ReplayD"]
    loads = {name: 0 for name in sections}
    header = """namespace SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

"""
    jobs = {name: "import SmallSeed.Input\n\n" + header for name in sections}
    for length, statement in sorted(moves + ref_moves, key=lambda row: -row[0]):
        name = min(sections, key=loads.get)
        jobs[name] += statement + "\n"
        loads[name] += length
    if flat:
        witness = witness.replace("import SmallSeed.Prefix", "import SmallSeed.Fast")
    outputs = {OUTPUT: witness}
    imports = ""
    for name in sections:
        if loads[name] or "theorem " in jobs[name]:
            outputs[OUTPUT.with_name(name + ".lean")] = jobs[name] + "end SmallSeed\n"
            imports += "import SmallSeed." + name + "\n"
    final = imports + "\n" + header + f"""-- Keep proof assembly from unnecessarily evaluating long trajectories.
attribute [local irreducible] drive

theorem verified : Checks candidate where
  fits := by decide +kernel
  encoded := by decide +kernel
  distinct := by decide +kernel
  replay := {replay}
  refReplay := by
    have replayed := {ref_replay}
    exact replayed
  united := by decide +kernel
  projected := by decide +kernel
  closed := by decide +kernel
  clear := by decide +kernel

theorem cardinality : candidate.board.card = {n} := verified.card

theorem initial_color : decide ((0,0) ∈ candidate.board) = {str(start in cells).lower()} :=
  verified.origin_color.trans (by decide +kernel)

theorem counterexample :
    ∃ X : Finset Cell, X.card = {n} ∧
      (∀ T P : Nat, 0 < P → ∃ t ≥ T, turn (run X t) ≠ turn (run X (t+P))) ∧
      ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run X (T+j))) :=
  ⟨candidate.board,cardinality,verified.nonperiodic,verified.not_highway⟩

theorem ref_time : clock candidate.lapNo = {clock} := by decide +kernel

theorem synchronized (t : Nat) :
    pose (run candidate.board ({delay} + t)) = candidate.start.frame (pose (run seed ({clock} + t))) ∧
    turn (run candidate.board ({delay} + t)) = turn (run seed ({clock} + t)) :=
  ⟨(verified.sync t).1,verified.turns t⟩

{lower}end SmallSeed
"""
    outputs[OUTPUT.with_name("Verified.lean")] = final
    return outputs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("board", type=Path, help="JSON containing black, pos, heading, steps, and optional lap k")
    ap.add_argument("--steps", type=int, help="prefix length for files without steps")
    ap.add_argument("--check", action="store_true", help="test source agreement without writing")
    args = ap.parse_args()
    data = json.loads(args.board.read_text(encoding="utf-8"))
    points = data.get("black", data.get("cells"))
    check(isinstance(points, list), "Expected an array of black cells")
    cells = [point(p) for p in points]
    check(data.get("count", len(cells)) == len(cells), "Declared count does not match input")
    start = point(data.get("pos", data.get("start")))
    heading = data["heading"]
    if isinstance(heading, str):
        labels = ["N", "E", "S", "W", "NORTH", "EAST", "SOUTH", "WEST"]
        heading = labels.index(heading.upper()) % 4
    delay = data.get("steps", args.steps)
    check(args.steps is None or delay == args.steps, "Conflicting delay lengths")
    outputs = render(cells, start, heading, delay, data.get('k', 0))
    if args.check:
        for path, content in outputs.items():
            check(path.read_bytes() == content.encode(), f"{path} differs, regenerate and review")
        print("All generated Lean sources match the JSON state and synchronization time.")
    else:
        for path, content in outputs.items():
            path.write_bytes(content.encode())
        print(f"Wrote {len(outputs)} Lean modules. Run lake build to check the proof.")


if __name__ == "__main__":
    main()
