# Sum-of-Squares hypercontractivity certification and Khot–Vishnoi refutation

A constant-degree (4-round) Sum-of-Squares relaxation certifies the $2 \to 4$ hypercontractive norm bound on the degree-$d$ Fourier projection operator, and 8 rounds of Sum-of-Squares refute the canonical Unique Games integrality-gap instances built from the Khot–Vishnoi quotient noisy cube.

## Statement

1. *Constant-degree SoS hypercontractivity* (Theorem 2.2): For every integer $d \ge 1$, the degree-$4$ Sum-of-Squares tensor relaxation certifies the $2 \to 4$ hypercontractivity bound $\|P_d f\|_4^4 \le 9^d \|P_d f\|_2^4$ for the degree-$d$ Fourier projection operator $P_d$ on $\{-1, 1\}^n$.
2. *Refuting Khot–Vishnoi Unique Games instances* (Theorem 6.1, restating informal Theorem 2.6): for sufficiently small $\varepsilon$, sufficiently large alphabet size $k$ and every $n$, let $W$ be an $n$-variable, $k$-alphabet Unique Games instance obtained by composing the Khot–Vishnoi quotient noisy cube instance with the long-code alphabet reduction of Khot–Kindler–Mossel–O'Donnell, so that the best assignment satisfies at most an $\varepsilon$ fraction of the constraints. Then eight rounds of the Sum-of-Squares relaxation output at most $1/100$ on $W$. (Informal Theorem 2.6 also names the short-code instances; this page states only the formal theorem.)

## Expansion

Factor the Barak–Brandão–Harrow–Kelner–Steurer–Zhou result into three components:

1. *Degree-$4$ SoS proof of $2 \to 4$ hypercontractivity*: prove the two-point inequality $(a^2 + 3 b^2)^2 - (a^4 + 6 a^2 b^2 + b^4) \ge 0$ as an explicit sum of squares and tensorize over $n$ coordinates to bound the degree-$4$ Tensor-SDP value of $P_d$ by $9^d$.
2. *SoS certification of small-set expansion from $2 \to 4$ bounds*: prove in constant-degree SoS (Lemma 6.7, used in the proof of Theorem 6.1, lifts this to SoS for the noise graph $T_{1-\varepsilon}$ only; the general-graph SoS statement is derived) the norm-to-expansion direction of Theorem 2.4: for a regular graph $G$, with $P_{\ge\lambda}(G)$ the projector onto the eigenvectors of eigenvalue at least $\lambda$, a certified bound $\|P_{\ge\lambda}(G)\|_{2 \to 4} \le \varepsilon / \delta^{1/4}$ implies that every set of measure at most $\delta$ has expansion at least $1 - \lambda - \varepsilon^2$.
3. *Eight-round refutation of Khot–Vishnoi Unique Games instances*: apply the certified hypercontractivity of the noisy-cube and short-code eigenspaces to bound the 8-round SoS value of the Khot–Vishnoi Unique Games instances by at most $1/100$.

## Depends on

- [Sums-of-Squares proof system](../../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)
- [Level-r pseudo-expectation functional](level-r-pseudo-expectation-functional.md)
- [Level-r Sum-of-Squares relaxation](level-r-sos-relaxation.md)
- [The small-set expansion hypothesis](../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/small-set-expansion-hypothesis.md)
- [The Unique Games Conjecture](../../../pcp-and-inapproximability/pcp-constructions/the-unique-games-conjecture.md)
- [Khot–Vishnoi integrality gaps for unique games and cut problems](../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/khot-vishnoi-gap.md)

## Proof depends on

- [Sums-of-Squares proof system](../../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)
- [The small-set expansion hypothesis](../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/small-set-expansion-hypothesis.md)
- [The Unique Games Conjecture](../../../pcp-and-inapproximability/pcp-constructions/the-unique-games-conjecture.md)
- [Khot–Vishnoi integrality gaps for unique games and cut problems](../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/khot-vishnoi-gap.md)

## Sources

- B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. Kelner, D. Steurer, and Y. Zhou, "Hypercontractivity, sum-of-squares proofs, and their applications", *Proceedings of the 44th Annual ACM Symposium on Theory of Computing (STOC)*, pp. 307–326, 2012 (numbering of arXiv:1205.4484v3): Theorem 2.2 with Lemma 5.1 (Section 5; Tensor-SDP is the level-4 SoS relaxation), Theorem 2.4(1), and Theorem 6.1 (restating Theorem 2.6), [https://doi.org/10.1145/2213977.2214006](https://doi.org/10.1145/2213977.2214006).
