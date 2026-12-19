# Affine rescaling of Monge–Ampère sections

Let $u$ be strictly convex on an open convex set $U\subseteq\mathbb R^n$ and suppose $\lambda\,dx\le\mu_u\le\lambda^{-1}dx$ for $0<\lambda\le1$. Fix $x\in U$ and $p\in\partial u(x)$. For all sufficiently small $t>0$, the section

$$
S=\{z\in U:u(z)-u(x)-p\cdot(z-x)<t\}
$$

has compact closure in $U$ and admits an affine normalization. For a normalizing map $A(z)=Mz+b$ with $\det M>0$, define $v$ by

$$
v(Az)=(\det M)^{2/n}\bigl(u(z)-u(x)-p\cdot(z-x)-t\bigr)\qquad(z\in\overline S).
$$

Then $v=0$ on $\partial A(S)$ and $\lambda\,dx\le\mu_v\le\lambda^{-1}dx$ in $A(S)$.

## Depends on

- [Aleksandrov solution of the Monge–Ampère equation](aleksandrov-solution.md)
- [Convex and strictly convex functions](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Normalized convex domain](normalized-convex-domain.md)
- [Subdifferential of a convex function](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

- [John's theorem and Banach–Mazur distance to the Euclidean ball](../../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/john-dvoretzky-and-santalo/john-theorem-and-banach-mazur-distance.md)
- [Monge–Ampère measure of a convex function](monge-ampere-measure.md)

## Sources

- A. Figalli, [*On the Monge-Ampère equation*](https://arxiv.org/pdf/1805.05028v1), Astérisque 414 (2019), arXiv:1805.05028v1, §3.4, pp. 1147–09 to 1147–10, Lemma 3.10 and (11)–(12).
- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, §2.4, pp. 15–16, (2.22)–(2.24).
