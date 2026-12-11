# Ancient κ-solutions of Ricci flow

An ancient $\kappa$-solution is a complete, connected, nonflat smooth Ricci flow defined on $(-\infty, 0]$ with bounded nonnegative curvature operator on every compact time subinterval that is $\kappa$-noncollapsed at all scales.

Fix a dimension $n \ge 2$ and a constant $\kappa > 0$. A smooth solution $(M^n, g(t))$ of Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ defined on the ancient time interval $(-\infty, 0]$ is an **ancient $\kappa$-solution** if:

1. (**Completeness and bounded curvature.**) $M^n$ is connected and without boundary, $(M^n, g(t))$ is complete for every $t \le 0$, is nonflat (not identically zero curvature), and satisfies $\sup_{M \times [a, 0]} |\operatorname{Rm}|_{g(t)} < \infty$ for every $a < 0$.
2. (**Nonnegative curvature operator.**) $\operatorname{Rm}(g(t)) \ge 0$ everywhere on $M^n \times (-\infty, 0]$ (in dimension $n = 3$, this is equivalent to nonnegative sectional curvature).
3. (**Scale-invariant $\kappa$-noncollapsing.**) For every $(x, t) \in M^n \times (-\infty, 0]$ and every scale $r > 0$ such that $|\operatorname{Rm}(y, s)|_{g(s)} \le r^{-2}$ on the parabolic neighborhood $B_{g(t)}(x, r) \times [t - r^2, t]$, the metric ball satisfies

$$\operatorname{Vol}_{g(t)}\!\left(B_{g(t)}(x, r)\right) \ge \kappa r^n.$$

Using Perelman's reduced distance $\ell$ based at $(p, 0)$, choosing basepoints $q(\bar\tau)$ with $\ell(q(\bar\tau), \bar\tau) \le n/2$, and taking a sequence $\bar\tau_k \to \infty$, the rescaled flows $\bar\tau_k^{-1} g(-\bar\tau_k \bar\tau)$ subconverge in the pointed Cheeger–Gromov topology to a nonflat **asymptotic gradient shrinking Ricci soliton**.

In dimension $n = 3$, canonical examples are the shrinking round spherical space forms $S^3 / \Gamma$, the shrinking round cylinder $S^2 \times \mathbb{R}$ and its $\mathbb{Z}_2$-quotient, the rotationally symmetric steady Bryant soliton, and Perelman's $\mathrm{O}(3)$-symmetric compact ovaloid (and by Brendle's 2020 classification, every noncompact three-dimensional $\kappa$-solution is isometric up to scaling to a round cylinder, its $\mathbb{Z}_2$-quotient, or the Bryant soliton).

## Depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Perelman's no local collapsing theorem for Ricci flow](../ricci-flow-and-perelman-monotonicity/perelman-no-local-collapsing.md)
- [Gradient shrinking Ricci soliton](../is-gradient-shrinking-ricci-soliton.md)
- [Perelman's reduced distance and monotonicity of reduced volume](perelman-reduced-distance-and-volume-monotonicity.md)

## Proof depends on

- [Perelman's no local collapsing theorem for Ricci flow](../ricci-flow-and-perelman-monotonicity/perelman-no-local-collapsing.md)
- [Perelman's reduced distance and monotonicity of reduced volume](perelman-reduced-distance-and-volume-monotonicity.md)

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §§38–39, Definition 38.1 and Proposition 39.1.
- J. Morgan and G. Tian, [*Ricci Flow and the Poincaré Conjecture*](https://bookstore.ams.org/cmim-3), AMS Clay Mathematics Monographs 3, 2007, Ch. 9, §§9.1–9.3.
- S. Brendle, [*Ancient solutions to the Ricci flow in dimension 3*](https://doi.org/10.4310/ACTA.2020.v225.n1.a1), Acta Math. 225 (2020), 1–102, Theorem 1.1.
