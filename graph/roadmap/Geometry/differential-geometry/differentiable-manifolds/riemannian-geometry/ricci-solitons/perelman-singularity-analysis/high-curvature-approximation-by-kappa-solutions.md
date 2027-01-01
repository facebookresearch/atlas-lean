# High-curvature regions of pinched noncollapsed Ricci flows

Fix $\varepsilon,\kappa,\sigma>0$ and a smooth positive nondecreasing function $\Phi$ on $\mathbb R$ such that $\Phi(u)/u$ decreases to zero as $u\to\infty$ on $u>0$. There is a scale $r_0=r_0(\varepsilon,\kappa,\sigma,\Phi)>0$ with the following property.

Let $(M,g(t))$ be a smooth three-dimensional Ricci flow on $[0,T]$, $T\ge 1$, with complete slices and sectional curvature bounded on compact time intervals. Write $R$ for scalar curvature and $|\mathrm{Rm}|$ for the maximum absolute sectional curvature at a point. Assume:

- At each point every sectional curvature is at least $-\Phi(R)$.
- For every $y\in M$, $0<r<\sigma$ and $r^2\le s\le T$, if $|\mathrm{Rm}|\le r^{-2}$ on $B_{g(s)}(y,r)\times[s-r^2,s]$, then $\operatorname{Vol}_{g(s)} B_{g(s)}(y,r)\ge\kappa r^3$.

Every $(x,t)$ with $1\le t\le T$ and $Q=R(x,t)\ge r_0^{-2}$ admits an [$\varepsilon$-approximation by an ancient $\kappa$-solution](kappa-solution-approximation.md). The comparison is on the ball of radius $(\varepsilon Q)^{-1/2}$ measured at $t$, for the backward time interval of length $(\varepsilon Q)^{-1}$, after rescaling by $Q$.

## Depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Ancient κ-solutions of Ricci flow](ancient-kappa-solutions-of-ricci-flow.md)
- [Approximation by an ancient κ-solution at the curvature scale](kappa-solution-approximation.md)
- [Scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Sectional curvature](../../curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Riemann curvature](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Riemannian distance](../../riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Point selection for the canonical neighborhood theorem](canonical-neighborhood-point-selection.md)
- [Curvature scale derivatives at modeled points](modeled-point-derivative-bounds.md)
- [Shi's local derivative estimates](../ricci-flow-curvature-and-kahler/shi-derivative-estimates.md)
- [Hamilton compactness for pointed Ricci flows](hamilton-compactness-for-pointed-ricci-flows.md)
- [Hamilton's trace Harnack inequality](hamilton-trace-harnack-inequality.md)
- [Compactness of pointed three-dimensional κ-solutions](kappa-solution-compactness.md)
- [Toponogov's triangle comparison theorem](../../sphere-theorem/comparison-geometry/toponogov-comparison-theorem.md)
- [Space of directions and metric tangent cone](../../../../../metric-geometry/alexandrov-curvature-bounds/alexandrov-spaces-curvature-bounded-below/tangent-cone-as-pointed-limit.md)
- [Cheeger–Gromoll splitting theorem](../../sphere-theorem/comparison-geometry/cheeger-gromoll-splitting-theorem.md)
- [Scalar curvature minimum principle](../ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://msp.org/gt/2008/12-5/gt-v12-n5-p03-s.pdf), Geometry & Topology 12 (2008), version of 20 February 2013, §3, p. 2594 (curvature convention), Definition 26.1, p. 2645, Definition 52.1, p. 2698, Theorem 52.7 and Remarks 52.8 and 52.19, pp. 2699–2707.
