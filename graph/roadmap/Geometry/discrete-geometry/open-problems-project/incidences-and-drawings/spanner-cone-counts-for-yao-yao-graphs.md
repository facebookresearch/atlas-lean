# Which Yao–Yao cone counts admit a uniform stretch bound?

**Question as posed (TOPP 70).** For which numbers of sectors $k$ is there a finite $t_k$ such that for every finite planar set $P$, the graph $YY_k(P)$ is a geometric $t_k$-spanner? Uniformity here means independence from $P$ for a fixed $k$, not that the same number must work for all $k$.

The [degree bound](degree-bound-for-yao-yao-graphs.md) is not a stretch bound. The [odd-count counterexamples](odd-yao-yao-nonspanner-proof/odd-yao-yao-nonspanner-theorem.md) exclude every fixed odd $k\ge3$ under their convention, and the [large-even theorem](large-even-yao-yao-spanner-proof/large-even-yao-yao-spanner-theorem.md) gives a positive result for even $k\ge84$ under its convention. These two statements are not a classification of all cone counts. In particular, the lower cutoff in the positive theorem does not assert that every smaller even count fails or is unresolved.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](incoming-pruning-in-a-yao-yao-graph.md).
- [Geometric spanner](../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

The classification question does not assume an answer.

## Expansion

State the exact counts and sector conventions for each positive or negative result. Distinguish a uniform bound on length for all point sets from a finite stretch on one graph, a bounded degree, and weaker conditions on the region containing a path.

## Sources

- [The Open Problems Project, problem 70](https://topp.openproblem.net/p70), question about the sparse graph after pruning.
- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, Theorem 2.
- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Conjecture 4 and Theorem 5.
