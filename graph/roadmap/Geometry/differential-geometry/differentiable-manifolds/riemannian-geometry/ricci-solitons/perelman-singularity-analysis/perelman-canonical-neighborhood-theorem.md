# Perelman's canonical neighborhood theorem in dimension three

At sufficiently high scalar curvature, a closed three-dimensional Ricci flow has a neck, a cap or a controlled closed component around the point. The threshold can depend on the initial metric and the time horizon; the geometric constants do not.

Let $(M^3,g(t))$, $0\le t<T<\infty$, be a smooth Ricci flow on a connected, closed, oriented manifold with $|\mathrm{Rm}(g(0))|\le 1$. Here $|\mathrm{Rm}|$ denotes the largest absolute sectional curvature at a point, $R$ denotes scalar curvature and $B_t$ is an open metric ball at time $t$.

For every sufficiently small $\varepsilon>0$ there are positive constants $A,D,\eta$ depending only on $\varepsilon$ and a scale $r_0=r_0(\varepsilon,g(0),T)>0$ such that the following holds at every $(x,t)$ with $Q=R(x,t)\ge r_0^{-2}$. At that point,

$$|\nabla(R^{-1/2})|_{g(t)}\le\eta/2,\qquad |\partial_t(R^{-1})|\le\eta.$$

There are a radius $r\in[Q^{-1/2},A Q^{-1/2}]$ and an open neighborhood $U$ of $x$ with

$$\overline{B_t(x,r)}\subseteq U\subseteq B_t(x,2r),\qquad D^{-1}Q\le R(y,t)\le DQ\quad(y\in U).$$

One of the following holds:

1. $U$ is the final slice of a [strong $\varepsilon$-neck](strong-epsilon-neck.md) at $(x,t)$.
2. $U$ is an [$\varepsilon$-cap](epsilon-cap.md) in the time-$t$ slice, with a spatial $\varepsilon$-neck whose complement in $U$ is compact.
3. $U$ is a closed component diffeomorphic to $S^3$ or $\mathbb{RP}^3$, with all sectional curvatures greater than $D^{-1}Q$.
4. $U$ is a closed component which, up to scale, is [$\varepsilon$-close](ricci-flow-closeness.md) in $C^{\lfloor\varepsilon^{-1}\rfloor+1}$ to a round spherical space form $S^3/\Gamma$, where $\Gamma$ is a finite group of isometries acting freely.

## Depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Smooth ε-closeness of Ricci flow regions](ricci-flow-closeness.md)
- [Strong ε-necks](strong-epsilon-neck.md)
- [Spatial ε-necks and ε-caps](epsilon-cap.md)
- [Riemann curvature](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Sectional curvature](../../curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Riemannian gradient](../../riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Riemannian distance](../../riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)
- [Round sphere metric](../../conformal-classes-of-riemannian-metrics/round-sphere-metric.md)

## Proof depends on

- [Perelman's no local collapsing theorem](../ricci-flow-and-perelman-monotonicity/perelman-no-local-collapsing.md)
- [Hamilton–Ivey pinching estimate](../ricci-flow-curvature-and-kahler/hamilton-ivey-pinching-estimate.md)
- [High-curvature regions of pinched noncollapsed Ricci flows](high-curvature-approximation-by-kappa-solutions.md)
- [Universal scalar curvature derivative bounds on three-dimensional κ-solutions](kappa-solution-derivative-bounds.md)
- [Canonical neighborhoods in three-dimensional κ-solutions](kappa-solution-neighborhoods.md)

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://msp.org/gt/2008/12-5/gt-v12-n5-p03-s.pdf), Geometry & Topology 12 (2008), version of 20 February 2013, §3, p. 2594 (curvature convention); §3.13, Claims 3.14–3.15 and (3.16), pp. 2598–2600 (finite-time setting); §67, p. 2739, opening application of Theorems 26.2 and 52.7 and Lemmas 59.4 and 59.7 at the first singularity; (59.5)–(59.6) and Lemma 59.7, pp. 2726–2727 (bounds); §69, Definition 69.1 and Remark 69.4, pp. 2749–2750 (neighborhood types in the flow, in particular closeness in case (d)).
