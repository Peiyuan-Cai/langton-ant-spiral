"""Reconstruct local Langton turn counts from directed edge inventories.

No initial or final colors are supplied to the reconstruction.
The checks below are necessary. A legal chronological replay is still needed.
"""
from collections import Counter
from startup import advance, check


def trace(word):
    pose = (0, 0), 0
    dark, latest = set(), {}
    edges, packets = Counter(), Counter()
    for c in word:
        q, d = pose
        if q not in latest:
            if c == "L":
                dark.add(q)
        else:
            check(c != latest[q], "nonalternating word")
        latest[q] = c
        packets[q, d, c] += 1
        pose = advance(pose, c)
        edges[q, pose[1]] += 1
    return pose, dark, edges, packets


def reconstruct(edges, start, end):
    arrivals = Counter()
    for (q, e), count in edges.items():
        z, _ = advance((q, (e-1) % 4), "R")
        arrivals[z, e] += count
    arrivals[start] += 1
    arrivals[end] -= 1
    packets = Counter()
    for q in {q for q, _ in edges}:
        # At q the two possible inputs are d and d+2.
        d = (sum(q)-sum(start[0])+start[1]) % 2
        i, j = arrivals[q, d], arrivals[q, d+2]
        e, f = (d+1) % 4, (d-1) % 4
        k, h = edges[q, e], edges[q, f]
        check(min(i, j, k, h) >= 0 and i+j == k+h, "flow failed")
        # a = number of arrivals along d followed by R.
        # R minus L is 4a + j - i - 2k and must be -1, 0 or 1.
        a = (i+2*k-j+1)//4
        check(abs(4*a+j-i-2*k) <= 1, "forbidden residue")
        check(min(a, i-a, k-a, j-k+a) >= 0, "negative packet")
        packets[q, d, "R"] = a
        packets[q, d, "L"] = i-a
        packets[q, d+2, "L"] = k-a
        packets[q, d+2, "R"] = j-k+a
    return packets


def main():
    first = trace("LLLLRRRR")
    second = trace("RRRRLLLL")
    for end, dark, edges, packets in (first, second):
        check(reconstruct(edges, ((0, 0), 0), end) == packets, "wrong reconstruction")
        print("Minimum black sites", sorted(dark))
    check(first[0] == second[0] and first[2:] == second[2:], "inventories differ")
    check(first[1]-second[1] == {(0, 0), (0, -1)}, "wrong saving")
    print("Same directed edges and packets, two fewer black sites.")


if __name__ == "__main__":
    main()
