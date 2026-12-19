# The Aleksandrov equation for transport to a convex target

Let $X,Y\subseteq\mathbb R^n$ be bounded open sets with $Y$ convex. Let $f$ on $X$ and $g$ on $Y$ be probability densities with respect to Lebesgue measure, both between positive finite constants almost everywhere. Write $T=\nabla u$ for the optimal map from $f\,dx$ to $g\,dy$ for cost $|x-y|^2/2$, with convex potential $u:\mathbb R^n\to\mathbb R$.

For every Borel set $E\subseteq X$ one has

$$
\mu_u(E)=|\partial u(E)|=\int_E\frac{f(x)}{g(\nabla u(x))}\,dx.
$$

Here $\partial u$ is taken on $\mathbb R^n$ and the measure is restricted to $X$. The quotient is evaluated almost everywhere, where the gradient exists and belongs to $Y$ with positive target density.

## Depends on

- [Aleksandrov solution of the Monge–Ampère equation](aleksandrov-solution.md)
- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [Monge–Ampère equation for Brenier's convex potential](monge-ampere-equation-for-brenier-potential.md)
- [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)

## Expansion

Separate the area formula lower bound from equality on sets whose subgradient images lie in $Y$ up to null sets. For equality, isolate the exceptional slopes shared by two points using the convex conjugate. Then use (3.6) to place the image in $\overline Y$ and account for $\partial Y$.

## Sources

- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, §3.1, Theorem 3.1, p. 23, and Theorem 3.3, pp. 25–27, proof, Steps 1–3.
