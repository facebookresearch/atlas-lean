# Interior regularity of Brenier maps with convex target

Let $X,Y\subseteq\mathbb R^n$ be bounded open sets with $Y$ convex. Let $f$ on $X$ and $g$ on $Y$ be probability densities with respect to Lebesgue measure, both between positive finite constants almost everywhere. Write $T=\nabla u$ for the optimal map from $f\,dx$ to $g\,dy$ for cost $|x-y|^2/2$, with convex potential $u:\mathbb R^n\to\mathbb R$.

For some $\gamma\in(0,1)$ and $\varepsilon>0$, the map has a representative in

$$
C^{0,\gamma}_{\mathrm{loc}}(X)\cap W^{1,1+\varepsilon}_{\mathrm{loc}}(X;\mathbb R^n).
$$

Thus it is locally Hölder, and its components and their first weak derivatives are locally integrable to the power $1+\varepsilon$.

## Depends on

- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Hölder continuity on a set](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)
- [Sobolev class `W^{k,p}(U)`](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Weak derivative of order `m` on a set](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [`L^p` norm of a weak derivative](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/weak-deriv-norm.md)

## Proof depends on

- [The Aleksandrov equation for transport to a convex target](brenier-aleksandrov-equation.md)
- [Caffarelli's localization of contact sets](localization-of-contact-sets.md)
- [Interior gradient regularity under strict convexity](interior-gradient-of-strictly-convex-solutions.md)
- [Higher integrability of the Hessian on a normalized domain](higher-integrability-for-monge-ampere.md)

## Expansion

Treat strict convexity of the transport potential inside $X$ separately from localization on convex subdomains: an affine contact set must also be ruled out when it reaches their boundaries. Apply the interior gradient estimate on convex neighborhoods. For the Sobolev conclusion separate the higher integrability of the Hessian from the identification of the weak derivatives of $T$.

## Sources

- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, §3.2, Theorem 3.3, first conclusion, pp. 25–27, including the strict convexity step on p. 27.
- A. Figalli, [*On the Monge-Ampère equation*](https://arxiv.org/pdf/1805.05028v1), Astérisque 414 (2019), arXiv:1805.05028v1, p. 1147–14, Theorem 3.20, for the Hölder conclusion.
