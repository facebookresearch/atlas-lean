# A near-cubic upper bound for free four-ball tangents

For every $\varepsilon>0$ there is a constant $C_\varepsilon$ such that any family of $n$ unit balls in $\mathbb R^3$ in general position has at most $C_\varepsilon n^{3+\varepsilon}$ distinct lines tangent to four of the balls and disjoint from all the others. The constant is uniform over the families. Pairwise disjointness of the balls is not required.

This is the counting consequence of Agarwal, Aronov, Koltun and Sharir's bound on the combinatorial complexity of the space of free lines. It is not a cubic lower bound or a claim that a fixed direction attains the bound.

## Depends on

- [Free lines and four-ball tangents among unit balls](free-lines-among-unit-balls.md), including general position.

## Proof depends on

- [Projected disks describe free lines in a fixed direction](fixed-direction-projections-for-free-lines.md), for the relation between offsets, tangency and free lines. The proof of the upper bound also varies the direction.

## Expansion

- In the four-dimensional chart of nonhorizontal lines, identify the counted tangents with vertices on the boundary of the free-line region; choose coordinates to avoid horizontal vertices. State the deep-vertex reduction and the reference-direction averaging step from §2.
- Separate the balanced-grid recurrence of §3 from its input: the estimate on deep vertices of a doubly well-separated quadruple of groups of balls.
- In §§4–5, record the local sandwich regions between envelopes and the sparsity estimate for triples of function domains. Use the sparse-envelope vertex bound and then solve the recurrence. Counting all fourfold intersections of tangent surfaces would give only a quartic bound.

## Sources

- P. K. Agarwal, B. Aronov, V. Koltun and M. Sharir, [*Lines Avoiding Unit Balls in Three Dimensions*](https://doi.org/10.1007/s00454-005-1166-2), *Discrete & Computational Geometry* 34 (2005), 231–250, Theorem 1.1, the proof outline at the end of §1, and §§2–5.
- [The Open Problems Project, problem 61](https://topp.openproblem.net/p61), partial results, for the consequence stated as a line count.
