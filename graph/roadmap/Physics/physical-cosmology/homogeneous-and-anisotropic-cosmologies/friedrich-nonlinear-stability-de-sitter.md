# Friedrich's global nonlinear stability of de Sitter spacetime

Vacuum initial data with positive cosmological constant that are close to de Sitter data develop into solutions that are timelike and null geodesically complete and asymptotically simple, with smooth spacelike conformal boundaries in the past and future.

Setting: four spacetime dimensions, vacuum with $\Lambda > 0$, i.e. $\mathrm{Ric}(g) = \Lambda g$. De Sitter spacetime is $\mathbb{R} \times S^3$ with $g_{\mathrm{dS}} = -dt^2 + \tfrac{3}{\Lambda}\cosh^2\big(\sqrt{\Lambda/3}\,t\big)\, h_{S^3}$, $h_{S^3}$ the unit round metric. Initial data $(h,k)$ on $S^3$ satisfy the vacuum constraints $\mathcal{R}(h) + (\operatorname{tr}_h k)^2 - |k|_h^2 = 2\Lambda$ and $\operatorname{div}_h k - d\operatorname{tr}_h k = 0$; the de Sitter data at $t = 0$ are $\big(\tfrac3\Lambda h_{S^3}, 0\big)$.

**Theorem (Friedrich 1986).** There is $\varepsilon > 0$ such that every smooth solution $(h,k)$ of the vacuum constraints on $S^3$ that is $\varepsilon$-close to the de Sitter data in a Sobolev norm of sufficiently high order (as specified in the source) has a maximal globally hyperbolic development $(M,g)$ which is future and past timelike and null geodesically complete and asymptotically simple: there are a smooth Lorentzian manifold $(\tilde M,\tilde g)$ and a smooth function $\Theta \ge 0$ on $\tilde M$ with $M = \{\Theta > 0\}$, $\tilde g = \Theta^2 g$ on $M$, and $\partial M = \mathcal{I}^- \cup \mathcal{I}^+$, where $\Theta = 0$, $d\Theta \ne 0$ and $\mathcal{I}^\pm$ are spacelike hypersurfaces diffeomorphic to $S^3$; every inextendible null geodesic of $g$ has a past endpoint on $\mathcal{I}^-$ and a future endpoint on $\mathcal{I}^+$. The same paper proves the analogous semiglobal result for hyperboloidal data close to Minkowski data.

## Depends on

- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)
- [FLRW spacetimes are conformally flat](../../relativity-and-mathematical-physics/conformal-infinity-and-cosmology/flrw-conformally-flat.md)

## Proof depends on

- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)
- [FLRW spacetimes are conformally flat](../../relativity-and-mathematical-physics/conformal-infinity-and-cosmology/flrw-conformally-flat.md)

## Expansion

1. Show that with conformal time $\eta = \int dt/a(t)$, $a(t) = \sqrt{3/\Lambda}\cosh(\sqrt{\Lambda/3}\,t)$, one has $\eta \in (-\pi/2, \pi/2)$ and $g_{\mathrm{dS}} = a^2(-d\eta^2 + h_{S^3})$, so de Sitter is conformal to a bounded slab of the Einstein static universe.
2. Write Friedrich's conformal field equations for the unknowns $\tilde g$, $\Theta$, $s = \tfrac14\tilde\Box\Theta + \tfrac1{24}\tilde R\Theta$, the Schouten tensor of $\tilde g$ and the rescaled Weyl tensor $d^a{}_{bcd} = \Theta^{-1}C^a{}_{bcd}$; prove they are regular at $\Theta = 0$ and equivalent to $\mathrm{Ric}(g) = \Lambda g$ where $\Theta > 0$.
3. Choose gauge source functions that turn the conformal field equations into a symmetric hyperbolic evolution system, and prove propagation of the constraints and gauge conditions.
4. Translate the physical constraint data into conformal data on $\{\eta = 0\}$.
5. Apply Cauchy stability for symmetric hyperbolic systems on the compact slab $[-\pi/2 - \delta, \pi/2 + \delta] \times S^3$ around the de Sitter solution.
6. Show that $\Theta$ vanishes with non-zero gradient on two spacelike hypersurfaces $\mathcal{I}^\pm$ inside the slab, and deduce asymptotic simplicity and geodesic completeness of the physical metric.

## Sources

- H. Friedrich, "On the existence of n-geodesically complete or future complete solutions of Einstein's field equations with smooth asymptotic structure", Communications in Mathematical Physics 107 (1986), 587–609. DOI: 10.1007/BF01205488. Main theorems.
