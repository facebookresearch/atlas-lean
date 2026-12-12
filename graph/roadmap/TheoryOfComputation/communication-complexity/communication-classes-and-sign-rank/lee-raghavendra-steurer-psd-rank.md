# Lee–Raghavendra–Steurer: lower bounds on the size of SDP relaxations

Lee, Raghavendra and Steurer proved exponential lower bounds on the positive semidefinite rank of the correlation, cut and traveling salesman polytopes, so these polytopes have no small semidefinite extended formulations.

**Theorem (Lee–Raghavendra–Steurer, 2015).** For a nonnegative matrix $M \in \mathbb{R}_{\ge 0}^{p \times q}$, its positive semidefinite rank $\mathrm{rank}_{\mathrm{psd}}(M)$ is the least $r$ such that there are positive semidefinite $r \times r$ matrices $U_1, \ldots, U_p$ and $V_1, \ldots, V_q$ with $M_{ij} = \operatorname{tr}(U_i V_j)$ for all $i, j$. For a polytope $P$ with a slack matrix $S_P$, the least $r$ such that $P$ is a linear projection of an affine slice of the cone $\mathbb{S}^r_+$ of $r \times r$ positive semidefinite matrices (a spectrahedral lift of order $r$; this cone has dimension $r(r+1)/2$) equals $\mathrm{rank}_{\mathrm{psd}}(S_P)$, by the theorem of Gouveia, Parrilo and Thomas. Then:

1. the correlation polytope $\mathrm{COR}_n$ and the cut polytope $\mathrm{CUT}_n$ have psd rank (of their slack matrices) at least $2^{c\, n^{2/13}}$ for a constant $c > 0$ and all large $n$;
2. the traveling salesman polytope $\mathrm{TSP}_n$ on $n$ cities has psd rank at least $2^{c\, n^{1/13}}$ for a constant $c > 0$ and all large $n$.

Consequently none of these polytopes is a linear projection of an affine slice of $\mathbb{S}^r_+$ with $r = 2^{o(n^{2/13})}$ (respectively $r = 2^{o(n^{1/13})}$ for $\mathrm{TSP}_n$).

## Expansion

A psd factorization of size $r$ of the slack matrix yields, after an analytic rounding step (an approximation of the factors by low-degree polynomials via a quantum-learning style argument), a certificate that each slack function of the polytope is approximately a sum of squares of low-degree functions. Grigoriev's sum-of-squares degree lower bounds for random $3\mathrm{XOR}$ and knapsack instances then forbid small factorizations for $\mathrm{COR}_n$; the cut polytope is linearly isomorphic to $\mathrm{COR}_{n-1}$, and $\mathrm{COR}_m$ embeds in a face of $\mathrm{TSP}_n$ for $n = O(m^2)$, which halves the exponent to $1/13$.

Key unstated prerequisites needed before this node is ready for formalization:

- Psd rank and the Gouveia–Parrilo–Thomas correspondence between spectrahedral lifts of order $r$ and psd factorizations of slack matrices with $r \times r$ factors.
- Sum-of-squares degree lower bounds (Grigoriev) for $3\mathrm{XOR}$ and knapsack.
- Face embeddings $\mathrm{COR}_{m} \hookrightarrow \mathrm{CUT}_{m+1}$ and into $\mathrm{TSP}_{O(m^2)}$.

## Depends on

None.

## Proof depends on

- [Grigoriev's Sum-of-Squares degree lower bound for Boolean Knapsack](../../hierarchy-theorems-and-barriers/proof-complexity-and-barrier-frontiers/grigoriev-knapsack-sos-degree-lower-bound.md)
- [Grigoriev–Schoenebeck: linear-degree SoS lower bounds for random 3-XOR and 3-SAT](../../../Logic/proof-theory/sum-of-squares-lower-bounds-and-pseudocalibration/schoenebeck-random-xor-sat.md)

## Sources

- J. R. Lee, P. Raghavendra and D. Steurer, "Lower bounds on the size of semidefinite programming relaxations", Proceedings of the 47th Annual ACM Symposium on Theory of Computing (STOC 2015), 567–576, [doi:10.1145/2746539.2746599](https://doi.org/10.1145/2746539.2746599) (Theorem 1.1 and Corollary 1.2).
- J. Gouveia, P. A. Parrilo and R. R. Thomas, "Lifts of convex sets and cone factorizations", Mathematics of Operations Research 38(2) (2013), 248–264, [doi:10.1287/moor.1120.0575](https://doi.org/10.1287/moor.1120.0575) (the equivalence between lifts of a polytope through a cone and cone factorizations of its slack matrix, in particular for the psd cone).
