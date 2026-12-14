# Perelman's uniform noncollapsing theorem for Ricci flow

Let $M$ be a nonempty closed $n$-dimensional manifold, $n\ge2$, and let $g(t)$ be a smooth solution of Hamilton's Ricci flow on $[0,T)$, where $0<T<\infty$. For every scale $\rho>0$, there exists a constant

$$
\kappa=\kappa(g(0),T,\rho)>0
$$

such that $g(t)$ is $\kappa$-noncollapsed on the scale $\rho$ for every $t\in[0,T)$.

Explicitly, write $\operatorname{Rm}(g(t))$ for the [Riemann curvature tensor](../../curvature-of-riemannian-manifolds/riemann-curvature.md) and $\operatorname{Vol}_{g(t)}$ for Riemannian volume. For every $t\in[0,T)$, $p\in M$, and $0<r<\rho$, the geodesic ball $B_{g(t)}(p,r)$ satisfies

$$
\left(
|\operatorname{Rm}(g(t))|_{g(t)}(x)\le r^{-2}
\text{ for every }x\in B_{g(t)}(p,r)
\right)
\ \Longrightarrow\ 
\operatorname{Vol}_{g(t)}\!\left(B_{g(t)}(p,r)\right)\ge\kappa r^n.
$$

This rules out finite-time collapsed singularity models and provides the injectivity-radius lower bound needed for Cheeger–Gromov compactness of blow-up limits.

## Depends on

- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Kappa-noncollapsing on a scale](kappa-noncollapsing.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Proof depends on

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

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §13, uniform statement following the definition of $\kappa$-noncollapsing.
- J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, AMS Clay Mathematics Monographs 3, 2007, Ch. 8, Theorem 8.1.
