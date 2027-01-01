# Global transport diffeomorphism on smooth uniformly convex domains

Let $X,Y\subseteq\mathbb R^n$ be bounded open convex sets. Let $f$ and $g$ be probability densities on $X$ and $Y$, respectively, bounded above and away from zero almost everywhere. Let $T=\nabla u$ be the optimal map from $f\,dx$ to $g\,dy$ for cost $|x-y|^2/2$, with $u$ convex.

Assume $X,Y$ are smooth and uniformly convex. This means each has $C^\infty$ boundary and for each domain $U$ one radius $R>0$ works at every $z\in\partial U$ in the inclusion $U\subseteq B_R(z+R\nu_U(z))$, where $\nu_U$ is the inward unit normal and $B_R$ is an open Euclidean ball.

Let $k\ge0$ be an integer and $0<\alpha<1$. If $f\in C^{k,\alpha}(\overline X)$ and $g\in C^{k,\alpha}(\overline Y)$, then $T$ has a representative that is a $C^{k+1,\alpha}$ diffeomorphism from $\overline X$ onto $\overline Y$. Both it and its inverse have continuous derivatives through order $k+1$ up to the boundary, with the last derivatives $\alpha$-Hölder.

## Depends on

- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hölder continuity on a set](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)

## Proof depends on

- [Boundary differentiability of Brenier maps for Hölder densities](boundary-gradient-regularity-for-holder-densities.md): the case $k=0$, in both directions.
- [Obliqueness at corresponding boundary points](obliqueness-for-the-gradient-image-condition.md): for the linearized boundary condition.
- [The reverse quadratic transport map is the almost everywhere inverse](reverse-quadratic-transport.md)
- [Continuous equality on a set contained in the closure of its interior](continuous-equality-from-almost-everywhere-equality.md)

## Expansion

For $k\ge1$ develop a separate boundary regularity argument starting at $C^{2,\alpha}$ for the potential. Linearize the determinant equation and the target defining function composed with the gradient. Establish the boundary Schauder estimates for the resulting uniformly elliptic equation with oblique derivative data. Iterate through order $k+2$ for each potential. Treat extension of the inverse identities to the closures as a separate step.

## Sources

- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, §3.2, Theorem 3.3, last conclusion, pp. 25–26; p. 11, footnote 3.
