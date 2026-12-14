# Odd Yao–Yao graphs have no uniform stretch bound

Fix an integer $m\ge1$. For every finite $t\ge1$, there is a finite planar set $P$ for which the graph $YY_{2m+1}(P)$ is not a geometric $t$-spanner. The number of sectors is fixed as the point sets in the counterexample family vary. Use the convention of Jin, Li and Zhan's Definitions 2–3: sectors exclude their starting ray and include their ending ray, and incoming arcs are pruned before taking the undirected graph.

Jin, Li and Zhan (SoCG 2018, §1, p. 49:3) write that Conjecture 4 “is false for odd Yao-Yao graphs”.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), using the right-closed convention of the source.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

A long path between two sites is insufficient by itself: the argument must rule out short alternatives surviving both arc-selection steps.

## Expansion

Use the [proof roadmap](README.md) to separate the earlier three- and five-cone inputs from the recursive construction. For the recursive case, isolate the ordered hinge-set transitions, the exclusion of long-range connections, the separation estimate for one pair's extended hinge sets, and the recurrence for the total pair length. State each construction-specific lemma with its geometric and selection hypotheses before combining them.

## Sources

- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, LIPIcs 99, 49:1–49:15, Theorem 5 and the construction outline in §2.
- Y. Jin, J. Li and W. Zhan, [extended author version, arXiv:1704.03132v4](https://arxiv.org/abs/1704.03132v4), Theorem 4 and §§2–6, for the proof roadmap.
