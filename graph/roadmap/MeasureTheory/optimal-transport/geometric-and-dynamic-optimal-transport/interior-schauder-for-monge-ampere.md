# Interior Schauder estimate on a normalized domain

Let $U\subseteq\mathbb R^n$ be a normalized open convex domain and $u\in C(\overline U)$ an Aleksandrov solution of $\det D^2u=h$ in $U$, with $u=0$ on $\partial U$. Assume $0<\lambda\le h\le\lambda^{-1}$ almost everywhere.

Fix $0<\alpha<1$. If $h\in C^{0,\alpha}(U)$, then

$$
\|u\|_{C^{2,\alpha}(B_{1/2}(0))}\le C,
$$

where $C$ depends only on $n$, $\lambda$ and $\|h\|_{C^{0,\alpha}(B_1(0))}$ for this exponent. Here $B_r(0)$ denotes the open Euclidean ball. The Hölder norm of order $k,\alpha$ includes the suprema of derivatives through order $k$ and the $\alpha$-Hölder seminorm of the derivatives of order $k$.

## Depends on

- [Normalized convex domain](normalized-convex-domain.md)
- [Aleksandrov solution of the Monge–Ampère equation](aleksandrov-solution.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hölder continuity on a set](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)

## Proof depends on

- [Strict convexity and gradient regularity with zero boundary data](normalized-interior-gradient-regularity.md)
- [Affine rescaling of Monge–Ampère sections](affine-normalization-of-sections.md)
- [Comparison principle for Monge–Ampère measures](aleksandrov-comparison-principle.md)

## Expansion

Separate comparison with a zero-boundary solution of determinant one for nearly constant data, interior derivative bounds for the comparison solution, and the iteration on rescaled sections controlling the Hessian oscillation.

## Sources

- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, §2.2, (2.6), p. 10, and §2.4, Theorem 2.19 and following paragraph, p. 18.
- A. Figalli, [*On the Monge-Ampère equation*](https://arxiv.org/pdf/1805.05028v1), Astérisque 414 (2019), arXiv:1805.05028v1, §3.4, p. 1147–11, Theorem 3.13 and following paragraph, for the local version.
