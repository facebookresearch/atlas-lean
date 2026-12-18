# Boundary differentiability of Brenier maps for Hölder densities

Let $X,Y\subseteq\mathbb R^n$ be bounded open convex sets. Let $f$ and $g$ be probability densities on $X$ and $Y$, respectively, bounded above and away from zero almost everywhere. Let $T=\nabla u$ be the optimal map from $f\,dx$ to $g\,dy$ for cost $|x-y|^2/2$, with $u$ convex.

Assume both domains have $C^2$ boundaries and are uniformly convex: for each domain $U$ there is a radius $R>0$ such that $U\subseteq B_R(z+R\nu_U(z))$ for every $z\in\partial U$, where $\nu_U$ is the inward unit normal and $B_R$ denotes an open Euclidean ball. For $0<\alpha<1$, suppose $f\in C^{0,\alpha}(\overline X)$ and $g\in C^{0,\alpha}(\overline Y)$.

Then $T$ has a representative in $C^{1,\alpha}(\overline X;\mathbb R^n)$. The map and its first derivatives extend continuously from $X$, with the extended derivative $\alpha$-Hölder on the closure.

## Depends on

- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hölder continuity on a set](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)

## Proof depends on

- [Hölder continuity of Brenier maps up to the boundary](boundary-holder-continuity-of-brenier-maps.md)
- [The reverse quadratic transport map is the almost everywhere inverse](reverse-quadratic-transport.md)
- [Continuous equality on a set contained in the closure of its interior](continuous-equality-from-almost-everywhere-equality.md)
- [Invariance of domain for charted spaces](../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-charted-space.md)
- [The Aleksandrov equation for transport to a convex target](brenier-aleksandrov-equation.md)
- [Interior regularity of Brenier maps for Hölder densities](interior-holder-data-for-brenier-maps.md)
- [Global second derivative regularity with prescribed gradient image](global-regularity-for-the-gradient-image-condition.md)

## Expansion

First establish $\nabla u(X)=Y$ using both continuous transport maps, the inverse identities on the closures and invariance of domain on the interiors. Then identify the prescribed density $h=f/(g\circ\nabla u)$, including its mass. Apply the fixed right hand side estimate first at a possibly smaller Hölder exponent and then at the full exponent.

## Sources

- T. Miura and F. Otto, [*Sharp boundary $\varepsilon$-regularity of optimal transport maps*](https://arxiv.org/pdf/2002.08668v2), Adv. Math. 381 (2021), arXiv:2002.08668v2, §1, pp. 3–4, discussion of global regularity across the page break.
- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, p. 11, footnote 3, for uniform convexity.
