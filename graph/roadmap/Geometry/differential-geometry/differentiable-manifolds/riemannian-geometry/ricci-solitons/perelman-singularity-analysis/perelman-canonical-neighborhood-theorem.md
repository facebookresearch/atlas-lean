# Perelman's canonical neighborhood theorem in dimension three

On any finite-time closed three-dimensional Ricci flow, every spacetime point of sufficiently high scalar curvature admits a rescaled neighborhood that is geometrically close to a strong $\varepsilon$-neck, an $\varepsilon$-cap, an $\varepsilon$-round spherical space form $S^3/\Gamma$, or a closed $C$-component diffeomorphic to $S^3$ or $\mathbb{RP}^3$.

Let $(M^3, g(t))$, $t \in [0, T)$, be a smooth solution of Hamilton's Ricci flow on a compact, connected, oriented smooth $3$-manifold $M^3$ without boundary, normalized so that $|\operatorname{Rm}(g(0))| \le 1$ everywhere on $M^3$ and $T < \infty$.

1. (**Compactness and universal noncollapsing of $3$-dimensional $\kappa$-solutions.**) For each fixed $\kappa > 0$, the space of pointed three-dimensional ancient $\kappa$-solutions $(N^3, h(t), p)$ normalized by $R_h(p, 0) = 1$ is compact in the pointed smooth Cheeger–Gromov topology. Moreover, there exists a universal constant $\kappa_0 > 0$ such that every three-dimensional ancient $\kappa$-solution is either a quotient of the shrinking round $3$-sphere $S^3 / \Gamma$ or a $\kappa_0$-solution.
2. (**Canonical neighborhood theorem.**) For every sufficiently small $\varepsilon > 0$, there exist universal constants $C_1(\varepsilon), C_2(\varepsilon) > 0$ and a threshold scale $r_0 = r_0(\varepsilon, g(0), T) > 0$ such that every spacetime point $(x, t) \in M^3 \times [0, T)$ with scalar curvature $R(x, t) \ge r_0^{-2}$ satisfies the universal derivative bounds

$$|\nabla(R^{-1/2})|_{g(t)}(x, t) \le C_1(\varepsilon), \qquad \left|\frac{\partial}{\partial t}(R^{-1})\right|(x, t) \le C_2(\varepsilon),$$

and possesses an open neighborhood $B$ of $x$ in $(M^3, g(t))$ such that, after rescaling by $R(x, t)$, $(B, R(x, t) g(t))$ is one of:

- a **strong $\varepsilon$-neck** (whose parabolic neighborhood is $\varepsilon$-close in $C^{\lfloor \varepsilon^{-1}\rfloor}$ to the evolving standard round cylinder $S^2 \times (-\varepsilon^{-1}, \varepsilon^{-1})$ on $[-1, 0]$);
- an **$\varepsilon$-cap** (a compact codimension-$0$ submanifold with boundary diffeomorphic to $B^3$ or $\mathbb{RP}^3 \setminus B^3$ whose boundary collar is an $\varepsilon$-neck);
- an **$\varepsilon$-round component** (a closed connected component that is $\varepsilon$-close to a constant-curvature spherical space form $S^3 / \Gamma$); or
- a closed **$C$-component** diffeomorphic to $S^3$ or $\mathbb{RP}^3$ of strictly positive sectional curvature with diameter and curvature ratios controlled by $C_1(\varepsilon)$.

## Depends on

- [Ancient κ-solutions of Ricci flow](ancient-kappa-solutions-of-ricci-flow.md)
- [Perelman's no local collapsing theorem for Ricci flow](../ricci-flow-and-perelman-monotonicity/perelman-no-local-collapsing.md)
- [Hamilton–Ivey pinching estimate and three-dimensional Ricci pinching](../ricci-flow-curvature-and-kahler/hamilton-ivey-pinching-estimate.md)
- [Shi's derivative estimates and curvature blow-up along Ricci flow](../ricci-flow-curvature-and-kahler/shi-derivative-estimates.md)

## Proof depends on

- [Ancient κ-solutions of Ricci flow](ancient-kappa-solutions-of-ricci-flow.md)
- [Perelman's no local collapsing theorem for Ricci flow](../ricci-flow-and-perelman-monotonicity/perelman-no-local-collapsing.md)
- [Hamilton–Ivey pinching estimate and three-dimensional Ricci pinching](../ricci-flow-curvature-and-kahler/hamilton-ivey-pinching-estimate.md)
- [Shi's derivative estimates and curvature blow-up along Ricci flow](../ricci-flow-curvature-and-kahler/shi-derivative-estimates.md)
- [Bishop–Gromov relative volume comparison theorem](../../riemannian-volume/volume-comparison/bishop-gromov-volume-comparison.md)

## Expansion

A complete expansion should break this theorem into:

1. Hamilton's Cheeger–Gromov compactness theorem for pointed Ricci flows with uniform curvature and basepoint injectivity-radius bounds.
2. Hamilton's trace differential Harnack inequality for Ricci flows with nonnegative curvature operator.
3. Compactness and canonical-neighborhood classification for three-dimensional ancient $\kappa$-solutions (using Bishop–Gromov volume comparison, asymptotic cones, and reduced volume).
4. Perelman's point-picking contradiction argument: assuming a sequence of high-curvature points violates the canonical-neighborhood conclusion, selecting a nearby point of comparable maximal curvature on a parabolic ball, rescaling, and extracting a three-dimensional ancient $\kappa$-solution via Hamilton–Ivey pinching and $\kappa$-noncollapsing.

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §§46–54, Theorem 52.7.
- J. Morgan and G. Tian, [*Ricci Flow and the Poincaré Conjecture*](https://bookstore.ams.org/cmim-3), AMS Clay Mathematics Monographs 3, 2007, Chs. 9–10, Theorems 9.95 and 10.2.
