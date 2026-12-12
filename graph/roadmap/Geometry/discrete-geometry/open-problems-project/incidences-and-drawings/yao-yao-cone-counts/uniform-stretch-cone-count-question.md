# Which Yao–Yao cone counts admit a uniform stretch bound?

**Question as posed (TOPP 70).** For which numbers of sectors $k$ is there a finite $t_k$ such that for every finite planar set $P$, the graph $YY_k(P)$ is a geometric $t_k$-spanner? Uniformity here means independence from $P$ for a fixed $k$, not that the same number must work for all $k$.

The [degree bound](../degree-bound-for-yao-yao-graphs.md) is not a stretch bound. The [odd-count counterexamples](../odd-yao-yao-nonspanner-proof/odd-yao-yao-nonspanner-theorem.md) exclude every fixed odd $k\ge3$ under their convention. The [large-even theorem](../large-even-yao-yao-spanner-proof/large-even-yao-yao-spanner-theorem.md) gives a positive result for even $k\ge84$ under its convention, while the [multiples-of-six theorem](multiple-of-six-yao-yao-spanners.md) gives positive results at $36,42,48,54,60,66,72,78$ as well as at larger multiples of six. Neither positive theorem supplies a verdict for every smaller even count. These results are not a classification of all cone counts.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md).
- [Geometric spanner](../../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

The classification question does not assume an answer.

## Expansion

State the exact counts and sector conventions for each positive or negative result. Distinguish a uniform bound on length for all point sets from a finite stretch on one graph, a bounded degree, and weaker conditions on the region containing a path. The counts not covered by a displayed bound need separate evidence; the threshold of that bound is not itself a statement about them.

## Sources

- [The Open Problems Project, problem 70](https://topp.openproblem.net/p70), question about the sparse graph after pruning.
- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, Theorem 2.
- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Conjecture 4 and Theorem 5.
- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196; [author version](https://arxiv.org/abs/1206.3628v1), §3, Theorem 8.
