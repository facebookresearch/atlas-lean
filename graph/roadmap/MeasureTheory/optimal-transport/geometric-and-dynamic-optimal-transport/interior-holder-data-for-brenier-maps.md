# Interior regularity of Brenier maps for Hölder densities

Let $X,Y\subseteq\mathbb R^n$ be bounded open sets with $Y$ convex. Let $f$ on $X$ and $g$ on $Y$ be probability densities with respect to Lebesgue measure, both between positive finite constants almost everywhere. Write $T=\nabla u$ for the optimal map from $f\,dx$ to $g\,dy$ for cost $|x-y|^2/2$, with convex potential $u:\mathbb R^n\to\mathbb R$.

Let $k\ge0$ be an integer and $0<\alpha<1$. If $f\in C^{k,\alpha}_{\mathrm{loc}}(X)$ and $g\in C^{k,\alpha}_{\mathrm{loc}}(Y)$, then $T$ has a representative in $C^{k+1,\alpha}_{\mathrm{loc}}(X;\mathbb R^n)$. Here $C^{j,\alpha}_{\mathrm{loc}}$ means $j$ continuous derivatives with the derivatives of order $j$ locally $\alpha$-Hölder.

## Depends on

- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hölder continuity on a set](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)

## Proof depends on

- [The Aleksandrov equation for transport to a convex target](brenier-aleksandrov-equation.md)
- [Interior regularity of Brenier maps with convex target](interior-regularity-of-brenier-maps.md)
- [Interior Schauder estimate on a normalized domain](interior-schauder-for-monge-ampere.md)

## Expansion

First treat the exponent of $f/(g\circ\nabla u)$ when the gradient is only Hölder. Separate the interior second derivative estimate, recovery of the full exponent once the gradient is locally Lipschitz, and higher derivative estimates for $k>0$.

## Sources

- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, §3.2, Theorem 3.3, second conclusion, pp. 25–26, and (3.4), p. 24.
