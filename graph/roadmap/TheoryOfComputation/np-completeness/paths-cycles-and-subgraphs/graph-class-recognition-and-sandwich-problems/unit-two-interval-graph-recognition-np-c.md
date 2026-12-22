# UNIT 2-INTERVAL GRAPH RECOGNITION is NP-complete

The UNIT 2-INTERVAL GRAPH RECOGNITION decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a finite simple undirected graph $G = (V, E)$. Question: is $G$ a unit 2-interval graph, that is, can each vertex be associated with the union of two disjoint closed real intervals of length $1$ so that two distinct vertices are adjacent exactly when their unions intersect?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIT 2-INTERVAL GRAPH RECOGNITION belongs to NP](part-03/unit-two-interval-graph-recognition-mem.md), and [SAT reduces to UNIT 2-INTERVAL GRAPH RECOGNITION](part-03/sat-dec-poly-many-one-red-unit-two-inter.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The UNIT 2-INTERVAL GRAPH RECOGNITION decision problem](unit-two-interval-graph-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIT 2-INTERVAL GRAPH RECOGNITION belongs to NP](part-03/unit-two-interval-graph-recognition-mem.md)
- [SAT reduces to UNIT 2-INTERVAL GRAPH RECOGNITION](part-03/sat-dec-poly-many-one-red-unit-two-inter.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. Ardévol Martínez, R. Rizzi, F. Sikora and S. Vialette, "Recognizing unit multiple interval graphs is hard", Discrete Applied Mathematics 360 (2025), 258-274, [doi:10.1016/j.dam.2024.09.011](https://doi.org/10.1016/j.dam.2024.09.011), Theorem 18 in this journal version ("Unit 2-Interval Recognition is NP-complete, even for graphs of degree at most 7"); the same result is Theorem 17 in the preprint [arXiv:2309.11908](https://arxiv.org/abs/2309.11908) (conference version: ISAAC 2023).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class gc_877 (unit 2-interval), problem Recognition: NP-complete.
