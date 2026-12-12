# Viscosity level-set mean curvature flow (Evans–Spruck and Chen–Giga–Goto)

For every continuous function $g : \mathbb{R}^{n+1} \to \mathbb{R}$ constant outside a compact set, the degenerate parabolic level-set equation $\partial_t u = |\nabla u|\operatorname{div}(\nabla u / |\nabla u|)$ admits a unique global continuous viscosity solution whose evolving zero level sets depend only on $\{g = 0\}$ and coincide with classical mean curvature flow while smooth.

Let $n \ge 1$ and let $g \in C^0(\mathbb{R}^{n+1})$ be constant outside a compact subset of $\mathbb{R}^{n+1}$. Consider the degenerate parabolic **level-set mean curvature flow equation**

$$\frac{\partial u}{\partial t} = |\nabla u|\,\operatorname{div}\!\left(\frac{\nabla u}{|\nabla u|}\right) = \sum_{i, j = 1}^{n+1} \left(\delta_{ij} - \frac{u_{x_i} u_{x_j}}{|\nabla u|^2}\right) u_{x_i x_j}, \qquad u(\cdot, 0) = g,$$

understood in the Crandall–Ishii–Lions viscosity sense (using the upper and lower semicontinuous envelopes of the singular operator at $\nabla u = 0$).

1. (**Global existence and uniqueness.**) There exists a unique continuous viscosity solution $u \in C^0(\mathbb{R}^{n+1} \times [0, \infty))$ that is constant outside a compact subset of $\mathbb{R}^{n+1} \times [0, T]$ for each $T > 0$, satisfying the comparison principle: $g_1 \le g_2$ implies $u_1 \le u_2$ everywhere.
2. (**Geometric invariance and consistency.**) The evolving zero level set $\Gamma_t = \{x \in \mathbb{R}^{n+1} : u(x, t) = 0\}$ depends only on the initial compact set $\Gamma_0 = \{g = 0\}$ (if $\psi : \mathbb{R} \to \mathbb{R}$ is continuous and strictly increasing with $\psi(0) = 0$, then $\psi \circ u$ solves the same equation with initial data $\psi \circ g$). Whenever $\Gamma_0$ is a compact smooth embedded hypersurface with maximal classical smooth MCF existence interval $[0, T_{\mathrm{cl}})$, $\Gamma_t$ coincides with the unique classical smooth mean curvature flow on $[0, T_{\mathrm{cl}})$ (Evans–Spruck 1992), continues globally past singularities while obeying the avoidance principle, and may exhibit non-uniqueness (**fattening**, where $\Gamma_t$ acquires nonempty interior) for non-generic initial sets such as critical cones.

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Mean curvature of a level set](../../level-set-mean-curvature.md)

## Proof depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Mean curvature of a level set](../../level-set-mean-curvature.md)

## Expansion

A complete expansion should decompose the viscosity level-set theory into:

1. Definition of Crandall–Ishii–Lions viscosity sub- and supersolutions for degenerate parabolic equations singular at $p = 0$.
2. Comparison principle for continuous viscosity solutions constant outside compact sets via variable doubling and the Jensen–Ishii theorem on sums.
3. Existence via vanishing-viscosity regularization $\partial_t u^\varepsilon = \sqrt{|\nabla u^\varepsilon|^2 + \varepsilon^2}\operatorname{div}\!\bigl(\nabla u^\varepsilon / \sqrt{|\nabla u^\varepsilon|^2 + \varepsilon^2}\bigr)$ (Evans–Spruck) or Perron's method (Chen–Giga–Goto).
4. Invariance under continuous monotone relabelings $\psi \circ u$ and consistency with classical smooth MCF via distance-function barriers.
5. Ilmanen's correspondence showing that when the level-set flow does not fatten, almost every level set yields a unit-density integral Brakke flow.

## Sources

- L. C. Evans and J. Spruck, [*Motion of level sets by mean curvature. I*](https://doi.org/10.4310/jdg/1214446559), J. Differential Geom. 33 (1991), 635–681, Theorems 4.2 and 5.1.
- L. C. Evans and J. Spruck, [*Motion of level sets by mean curvature. II*](https://doi.org/10.1090/s0002-9947-1992-1068927-8), Trans. Amer. Math. Soc. 330 (1992), 321–332, Theorem 6.1.
- Y.-G. Chen, Y. Giga, and S. Goto, [*Uniqueness and existence of viscosity solutions of generalized mean curvature flow equations*](https://doi.org/10.4310/jdg/1214446564), J. Differential Geom. 33 (1991), 749–786, Theorems 4.1.2 and 6.8.
- Y. Giga, [*Surface Evolution Equations: A Level Set Approach*](https://doi.org/10.1007/3-7643-7391-1), Monographs in Mathematics 99, Birkhäuser, 2006, Chs. 2–4.
