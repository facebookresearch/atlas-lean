# Bondi–Sachs mass-loss formula

**Theorem (Bondi, van der Burg, Metzner and Sachs 1962).** For a vacuum spacetime admitting Bondi–Sachs coordinates near future null infinity, the Bondi mass of the cuts $u = \text{const}$ of $\mathscr{I}^+$ satisfies $dM_B/du = -\frac{1}{32\pi}\oint N_{AB}N^{AB}\, d\Omega \le 0$: gravitational radiation, measured by the news tensor, can only carry mass away.

Setting. Units $G = c = 1$, signature $(-, +, +, +)$. $(M, g)$ solves the vacuum Einstein equation $R_{ab} = 0$ ([Einstein field equation](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md) with $T = 0$, $\Lambda = 0$) in a region covered by **Bondi–Sachs coordinates** $(u, r, x^A)$, $A = 2, 3$, with $u$ a retarded time whose level sets are null hypersurfaces, $r$ an areal radius along their generators, $x^A$ coordinates on $S^2$, and

$$
g = -\frac{V}{r} e^{2\beta}\, du^2 - 2 e^{2\beta}\, du\, dr + r^2 h_{AB} (dx^A - U^A du)(dx^B - U^B du), \qquad \det h_{AB} = \det s_{AB},
$$

where $s_{AB}$ is the unit round metric on $S^2$, with $d\Omega$ its area element and $D_A$ its covariant derivative. Assume that the metric functions admit expansions in $1/r$ as $r \to \infty$ at fixed $(u, x^A)$, uniformly with their derivatives, of the form

$$
\beta = O(r^{-2}), \quad U^A = O(r^{-2}), \quad V = r - 2m(u, x^A) + O(r^{-1}), \quad h_{AB} = s_{AB} + \frac{C_{AB}(u, x^A)}{r} + O(r^{-2}),
$$

so that the conformal completion attaches future null infinity $\mathscr{I}^+ = \{r = \infty\}$, with cuts $u = \text{const}$. Here $C_{AB}$ is trace-free with respect to $s_{AB}$, the **news tensor** is $N_{AB} = \partial_u C_{AB}$, and $m$ is the **mass aspect**. The **Bondi mass** of the cut at retarded time $u$ is

$$
M_B(u) = \frac{1}{4\pi} \oint_{S^2} m(u, x^A)\, d\Omega .
$$

**Statement.** The vacuum Einstein equation implies $\partial_u m = -\tfrac18 N_{AB}N^{AB} + \tfrac14 D_A D_B N^{AB}$, with indices moved by $s_{AB}$, and therefore

$$
\frac{dM_B}{du} = -\frac{1}{32\pi} \oint_{S^2} N_{AB} N^{AB}\, d\Omega \le 0 ,
$$

with equality at $u$ exactly when the news vanishes on that cut. In Bondi's axisymmetric gauge, $C_{AB}\,dx^A dx^B = 2c\,(d\theta^2 - \sin^2\theta\, d\phi^2)$ and the formula reads $dM_B/du = -\frac{1}{4\pi}\oint (\partial_u c)^2\, d\Omega$, Bondi's original form.

## Depends on

- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Proof depends on

- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: asymptotically simple spacetimes and the conformal boundary $\mathscr{I}^+$ (Penrose); existence of Bondi–Sachs coordinates and the hierarchy of the vacuum Einstein equations in them (hypersurface equations for $\beta$, $U^A$, $V$, evolution equation for $h_{AB}$, supplementary conditions); the asymptotic solution yielding the expansions above, the mass-aspect evolution equation and the gauge (BMS supertranslation) behavior of $C_{AB}$; the definition of the news as a gauge-invariant tensor on $\mathscr{I}^+$; the flux formula with matter, which adds a term from $\lim r^2 T_{uu} \ge 0$; and positivity of $M_B$ (Schoen–Yau; Horowitz–Perry) together with the limit $u \to -\infty$ relating $M_B$ to the ADM mass of [asymptotically flat initial data](../positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md).

## Sources

- H. Bondi, M. G. J. van der Burg and A. W. K. Metzner, "Gravitational waves in general relativity VII. Waves from axi-symmetric isolated systems", *Proceedings of the Royal Society of London A* 269 (1962), 21–52. https://doi.org/10.1098/rspa.1962.0161
- R. K. Sachs, "Gravitational waves in general relativity VIII. Waves in asymptotically flat space-time", *Proceedings of the Royal Society of London A* 270 (1962), 103–126. https://doi.org/10.1098/rspa.1962.0206
- R. Penrose, "Asymptotic properties of fields and space-times", *Physical Review Letters* 10 (1963), 66–68. https://doi.org/10.1103/PhysRevLett.10.66
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, §11.2 (Bondi energy and its decrease by gravitational radiation).
- R. Schoen and S.-T. Yau, "Proof that the Bondi mass is positive", *Physical Review Letters* 48 (1982), 369–371. https://doi.org/10.1103/PhysRevLett.48.369
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §19.8 (gravitational field energy).
