# Exact recombination on arbitrary sets of cells

A straight cut between the two square 144-cell donors produces a 143-cell board. Could a curved or disconnected interface do better? For recombinations preserving each cell's complete donor history the answer is no. There are exactly eight legal assignments after identifying cells with identical histories. Two of them attain 143.

This conclusion is specific to the two donors and this choice of local histories. Other evolutions need not satisfy these constraints.

## Local data and compulsory agreements

At each cell choose either donor's initial color and its entire ordered list of visits. Record the incoming and outgoing headings at every visit. They determine the observed color, since white turns right and black turns left. Every initial mark is read in both donors, so an empty local list always comes with initial color white.

Write $m_A(e)$ and $m_B(e)$ for the number of traversals of a directed lattice edge $e$ by the two paths. If the endpoints select different donors, the number of departures and arrivals along $e$ can agree only if $m_A(e)=m_B(e)$. At the start use the prescribed incoming heading as a virtual arrival. The last move into the common terminal cell counts as an arrival, though it produces no read there. Both corrections are identical in the two donors.

Join the endpoints of each unequal-count edge. Every connected component must be assigned to a single donor. This condition is necessary for arbitrary cell-by-cell choices. It does not impose any shape on the components. Marked cells whose incident edge counts all agree may still have different local histories and appear as singleton components.

## Order criterion

First require the chosen lists to agree on every directed edge count. Treat each visit as a distinct event and add one final arrival event at the terminal pose. Along each directed edge, pair its $j$-th departure with its $j$-th arrival in the local lists, omitting the virtual start arrival and including the final arrival. These pairs must coincide in any legal walk since a traversal is one step. Draw an arrow from the departure event to the arrival event. Also draw local order arrows between consecutive events at a cell, with the final arrival last at its site.

The assignment is realizable **if and only if this graph is acyclic**. The prescribed first read has no incoming traversal, the terminal event has no outgoing traversal, and every other event has one of each. Thus the traversal arrows alone form an initial-to-terminal path together with disjoint directed cycles. Acyclicity forces the path to contain every event. Every local order arrow must point forward on it, since a backward arrow would close a cycle. The path therefore reads the chosen lists in precisely their local orders. Their initial colors and alternating turns make it a legal ant walk. Conversely a legal walk orders all arrows forward.

The donors have the same endpoint test. Each cell has the final color of its chosen donor, so the new walk passes that test as well.

## Finite enumeration

From the repository root, set `mosaic` to the directory containing this note and run

```sh
mosaic=search/mosaic
d=$(mktemp -d)
python3 -B records/check.py --export "$d/records"
python3 -B "$mosaic/histories.py" "$d/records" "$d"
```

The program uses the exported `144.in` and the alternate 144 constructed from `145.in` by the edit set in `fusion.py`. Among all visited sites, 580 have unequal histories. Their eight forced components have the following sizes and costs when switched from the record to the alternate donor.

| Component size | 297 | 249 | 23 | 7 | 1 | 1 | 1 | 1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Population change | −2 | +1 | 0 | +1 | 0 | 0 | 0 | 0 |

Switching only the 297-cell component would reduce the population by two. Edge counts alone therefore permit an apparent cost of 142. The visit order rules it out.

The checker tries all $2^8=256$ assignments. For each assignment it follows the events from the common start and consumes each chosen list in order. An unavailable event or a wrong incoming heading rejects the choice. Success requires the specified terminal pose after exactly the sum of the list lengths. This direct test is equivalent to the order criterion and uses no hashing.

| Initial population | 143 | 144 | 145 |
| --- | ---: | ---: | ---: |
| Legal assignments | 2 | 4 | 2 |

The two minimum boards differ only at $(-2,-17)$ and $(-2,-16)$. The checker writes `history-143-21410.in` and `history-143-21430.in`. The latter is the square record from the horizontal construction. The former retains the same population and joins 20 steps earlier. The checker never reads the 143-cell result.
