# Gurvits: the weak membership problem for separable states is NP-hard

Gurvits proved that the weak membership problem for the convex set of separable bipartite density matrices, with the precision given in binary, is NP-hard, so no polynomial-time algorithm can decide separability to that precision unless P equals NP.

**Theorem (Gurvits, 2003/2004).** For $M \ge N \ge 2$ let $\mathrm{SEP}(M, N)$ be the convex hull of $\{xx^\dagger \otimes yy^\dagger : x \in \mathbb{C}^M, y \in \mathbb{C}^N, \|x\| = \|y\| = 1\}$, a compact convex subset of the real affine space of unit-trace Hermitian matrices on $\mathbb{C}^M \otimes \mathbb{C}^N$, with the Euclidean (Frobenius) norm $\|X\|_F = \sqrt{\mathrm{tr}(X^\dagger X)}$. For $\delta > 0$ let $S(K, \delta)$ be the set of points within distance $\delta$ of $K$ and $S(K, -\delta) = \{y \in K : B(y, \delta) \subseteq K\}$, balls taken within the affine space. The weak membership problem $\mathrm{WMEM}(\mathrm{SEP}(M,N), y, \delta)$ is: given a unit-trace Hermitian matrix $y$ with rational entries and a rational $\delta > 0$, either assert $y \in S(\mathrm{SEP}(M,N), \delta)$ or assert $y \notin S(\mathrm{SEP}(M,N), -\delta)$ (either assertion is acceptable when both are true). If $N \le M \le N(N-1)/2 + 2$, then $\mathrm{WMEM}$ for $\mathrm{SEP}(M, N)$ is $\mathrm{NP}$-hard with respect to the complexity measure $M + \langle y \rangle + \langle \delta \rangle$ (bit lengths of $y$ and $\delta$), under polynomial-time Turing reductions. In particular this holds for $M = N$.

*Promise version.* Consider the promise problem: given such $y$ and $\delta$, decide whether $y \in \mathrm{SEP}(M, N)$ or $\|y - \sigma\|_F > \delta$ for every $\sigma \in \mathrm{SEP}(M,N)$. Any algorithm for it, with arbitrary output off the promise, solves $\mathrm{WMEM}(\mathrm{SEP}(M,N), y, \delta)$: answer "inside" means assert $y \in S(\mathrm{SEP}, \delta)$ and answer "outside" means assert $y \notin S(\mathrm{SEP}, -\delta)$. If $y \in S(\mathrm{SEP}, -\delta)$ then $y$ is separable and the answer is "inside"; if $y \notin S(\mathrm{SEP}, \delta)$ the answer is "outside"; and in the remaining band both assertions are true. Hence the promise problem is $\mathrm{NP}$-hard in the same sense.

## Expansion

The set $\mathrm{SEP}(M, N)$ is well bounded: with $D = MN$ it contains the ball of radius $1/\sqrt{D(D-1)}$ around $I/D$ and lies in the ball of radius $\sqrt{(D-1)/D}$, so its encoding length is polynomial in $MN$. By the Yudin–Nemirovski theorem, a polynomial-time algorithm for weak membership in a well-bounded convex body gives one for weak validity (weak linear optimization), so it suffices to show that weak validity over $\mathrm{SEP}(M, N)$ is $\mathrm{NP}$-hard. Maximizing $\mathrm{tr}(C\,xx^\dagger \otimes yy^\dagger)$ for a suitable block Hermitian matrix $C$ built from real symmetric matrices $A_1, \dots, A_{M-1}$ reduces to maximizing $\sum_i (x^T A_i x)^2$ over unit vectors $x \in \mathbb{R}^l$, a problem shown $\mathrm{NP}$-hard by reduction from KNAPSACK when the number of matrices is at least $l(l-1)/2 + 1$; this gives the dimension range in the theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Separable states as a well-bounded convex body, with inner and outer balls around the maximally mixed state.
- Weak membership and weak validity problems and the Yudin–Nemirovski (Grötschel–Lovász–Schrijver) reduction between them.
- $\mathrm{NP}$-hardness of maximizing sums of squared quadratic forms over the unit sphere (reduction from KNAPSACK).

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../remaining-clauses-of-separable-states.md)

## Proof depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../remaining-clauses-of-separable-states.md)

## Sources

- L. Gurvits, “Classical complexity and quantum entanglement”, *Journal of Computer and System Sciences* 69(3) (2004), 448–484, [doi:10.1016/j.jcss.2004.06.003](https://doi.org/10.1016/j.jcss.2004.06.003) (Section 6: Definitions 6.1–6.2 of well-bounded sets and weak membership, the Yudin–Nemirovski reduction, Theorem 6.4 for the inner ball, Definition 6.6 and Theorem 6.7 for NP-hardness; numbering of the arXiv version [quant-ph/0303055](https://arxiv.org/abs/quant-ph/0303055)).
