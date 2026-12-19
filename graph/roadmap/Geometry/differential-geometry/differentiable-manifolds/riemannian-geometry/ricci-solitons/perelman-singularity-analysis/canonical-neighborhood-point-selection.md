# Point selection for the canonical neighborhood theorem

Fix $\varepsilon,\kappa,\sigma>0$. Let $g$ be a smooth three-dimensional Ricci flow on $[0,T]$, $1\le T<\infty$, with complete slices and bounded sectional curvature. Assume all sectional curvatures are at least $-\Phi(R)$, where $R$ is scalar curvature and $\Phi:\mathbb R\to(0,\infty)$ is smooth and nondecreasing with $\Phi(u)/u$ decreasing to zero for $u>0$ as $u\to\infty$.

Assume parabolic $\kappa$-noncollapsing below scale $\sigma$: for every $y\in M$, $0<r<\sigma$ and $r^2\le s\le T$, a bound of $r^{-2}$ on the absolute sectional curvatures on $B_{g(s)}(y,r)\times[s-r^2,s]$ implies $\operatorname{Vol}_{g(s)} B_{g(s)}(y,r)\ge\kappa r^3$.

Call a point of positive scalar curvature **bad** if it lacks an [$\varepsilon$-approximation by a $\kappa$-solution](kappa-solution-approximation.md). Suppose $(\hat x,\hat t)$ is bad, $\hat t\ge 1$, and $H>0$ satisfies $H/R(\hat x,\hat t)\le 1/10$.

There is a bad point $(x,t)$ with $1/2\le t\le\hat t$ and $Q=R(x,t)\ge R(\hat x,\hat t)$ such that **every** point $(y,s)$ satisfying

$$t-H/Q\le s\le t,\qquad R(y,s)\ge 2Q$$

admits the approximation. There is no distance restriction on $y$.

## Depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Approximation by an ancient κ-solution at the curvature scale](kappa-solution-approximation.md)
- [Ancient κ-solutions of Ricci flow](ancient-kappa-solutions-of-ricci-flow.md)
- [Scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Sectional curvature](../../curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Riemann curvature](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)
- [Riemannian distance](../../riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)

## Proof depends on

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://msp.org/gt/2008/12-5/gt-v12-n5-p03-s.pdf), Geometry & Topology 12 (2008), version of 20 February 2013, §3, p. 2594 (curvature convention), Definition 26.1, p. 2645, Definition 52.1 and Theorem 52.7, pp. 2698–2700, and Step 1, Lemma 52.9 and its proof, p. 2701 (the selection for a single index).
