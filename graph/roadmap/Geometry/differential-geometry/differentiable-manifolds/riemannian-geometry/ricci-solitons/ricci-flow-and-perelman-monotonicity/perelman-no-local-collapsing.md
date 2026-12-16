# Perelman's no local collapsing theorem for Ricci flow

A finite-time Ricci flow on a closed manifold cannot collapse locally at bounded curvature scales: for every scale $\rho > 0$ there exists $\kappa = \kappa(g(0), T, \rho) > 0$ depending on the initial metric, finite time horizon $T < \infty$, and $\rho$ such that every ball of radius $r \le \rho$ with $|\operatorname{Rm}| \le r^{-2}$ has volume at least $\kappa r^n$.

Let $(M, g(t))$, $t \in [0, T)$, be a smooth solution of Hamilton's Ricci flow on a compact $n$-dimensional manifold $M$ ($n \ge 2$) with finite time horizon $T < \infty$. Then for every scale $\rho > 0$ there exists a constant $\kappa = \kappa(g(0), T, \rho) > 0$ such that for all $t \in [0, T)$, $x_0 \in M$, and $r \in (0, \rho]$ satisfying

$$|\operatorname{Rm}(g(t))|_{g(t)} \le r^{-2} \qquad \text{everywhere on } B_{g(t)}(x_0, r),$$

the geodesic ball satisfies the uniform noncollapsing lower bound

$$\operatorname{Vol}_{g(t)}\!\left(B_{g(t)}(x_0, r)\right) \ge \kappa r^n.$$

This rules out finite-time collapsed singularity models and provides the injectivity-radius lower bound needed for Cheeger–Gromov compactness of blow-up limits.

## Depends on

- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Perelman's F- and W-entropy functionals and monotonicity formulas](perelman-f-and-w-entropy-monotonicity.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)
- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Kappa-noncollapsing on a scale](kappa-noncollapsing.md)

## Proof depends on

- [Perelman's F- and W-entropy functionals and monotonicity formulas](perelman-f-and-w-entropy-monotonicity.md)
- [Bishop–Gromov relative volume comparison theorem](../../riemannian-volume/volume-comparison/bishop-gromov-volume-comparison.md)
- [Perelman's infimal entropy](perelman-infimal-entropy.md)
- [Perelman's no local collapsing theorem in sequence form](perelman-no-local-collapsing-sequence.md)
- [Existence of a smooth minimizer for Perelman's infimal entropy](perelman-infimal-entropy-minimizer.md)
- [Monotonicity of Perelman's infimal entropy](perelman-infimal-entropy-monotonicity.md)
- [Entropy estimate from cutoffs on collapsed balls](collapsed-balls-entropy-estimate.md)
- Continuity of $\tau\mapsto\mu(g(0),\tau)$ for $\tau>0$, used in Kleiner–Lott §13.
- The extraction of a uniform constant depending on $g(0)$, $T$, and $\rho$ from the proof of Theorem 13.3, stated at the end of Kleiner–Lott §13.

## Expansion

Resolve the open prerequisites of the minimizer, monotonicity, cutoff-estimate, and sequence-form pages, including continuity of the initial-metric infimal entropy. Give a separate result for the uniform extraction stated at the end of Kleiner–Lott §13.

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §13, Theorem 13.3.
- J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, AMS Clay Mathematics Monographs 3, 2007, Ch. 8, Theorem 8.1.
