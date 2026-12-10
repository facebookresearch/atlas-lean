# Greenhill helical buckling threshold of a twisted and compressed rod

A straight, simply supported isotropic Kirchhoff rod of length $L > 0$ and bending stiffness $B > 0$ under combined axial end compression $P \in \mathbb{R}$ and end twisting moment $M \in \mathbb{R}$ first admits a nontrivial helical buckling mode precisely when $M^2 / (4 B^2) + P / B = \pi^2 / L^2$.

**Theorem (Greenhill).** Consider a naturally straight isotropic Kirchhoff rod of length $L > 0$ and bending stiffness $B > 0$, free of distributed loads ($\mathbf{f} \equiv \mathbf{0}, \mathbf{l} \equiv \mathbf{0}$), subjected to an axial compressive end force $P \in \mathbb{R}$ (with $P < 0$ representing axial tension $T = -P > 0$) and a constant axial twisting moment $M \in \mathbb{R}$. Writing a small transverse displacement of the centerline as $w(s) = x(s) + i y(s)$, the linearized Kirchhoff moment balance with zero lateral shear and simply supported ends ($w(0) = w(L) = 0$ and zero transverse bending moment $m_c = B w'' - i M w' = 0$ at $s = 0, L$) is

$$
B w'''(s) - i M w''(s) + P w'(s) = 0 \qquad \text{on } [0, L].
$$

Nontrivial solutions exist if and only if the discriminant $M^2 + 4 B P > 0$ and the real roots $k_1 > k_2$ of the characteristic quadratic $B k^2 - M k - P = 0$, whose separation is

$$
k_1 - k_2 = \sqrt{\frac{M^2}{B^2} + \frac{4 P}{B}},
$$

satisfy $(k_1 - k_2) L = 2 \pi n$ for some integer $n \ge 1$. The fundamental ($n = 1$) helical buckling threshold is therefore

$$
\frac{M^2}{4 B^2} + \frac{P}{B} = \frac{\pi^2}{L^2}.
$$

In particular, pure compression ($M = 0$) recovers the Euler load $P_{\mathrm{cr}} = \pi^2 B / L^2$, pure torsion ($P = 0$) yields the critical buckling torque $|M|_{\mathrm{cr}} = 2 \pi B / L$, and a rod under tension $T = -P > 0$ buckles in the infinite-length limit $L \to \infty$ at $|M| = 2\sqrt{B T}$.

## Depends on

- [Kirchhoff rod static equilibrium equations](kirchhoff-rod-equilibrium-equations.md)
- [Kirchhoff kinetic analogy and conserved first integrals](kirchhoff-kinetic-analogy-and-first-integrals.md)
- [Pinned buckling mode](../../column-buckling/column-buckling-explicit-eigenpairs-and-the-pinn/pinned-mode.md)

## Proof depends on

- [Kirchhoff rod static equilibrium equations](kirchhoff-rod-equilibrium-equations.md)
- [Kirchhoff kinetic analogy and conserved first integrals](kirchhoff-kinetic-analogy-and-first-integrals.md)
- [Pinned buckling mode](../../column-buckling/column-buckling-explicit-eigenpairs-and-the-pinn/pinned-mode.md)

## Sources

- A. G. Greenhill, "On the strength of shafting when exposed both to torsion and to end thrust", *Proceedings of the Institution of Mechanical Engineers* 34 (1883), 182–225, [doi:10.1243/PIME_PROC_1883_034_013_02](https://doi.org/10.1243/PIME_PROC_1883_034_013_02).
- A. Goriely and M. Tabor, "Nonlinear dynamics of filaments IV: Spontaneous looping of twisted elastic rods", *Proceedings of the Royal Society of London A* 454 (1998), 3183–3202, Section 2, [doi:10.1098/rspa.1998.0297](https://doi.org/10.1098/rspa.1998.0297).
- B. Audoly and Y. Pomeau, *Elasticity and Geometry: From Hair Curls to the Non-linear Response of Shells* (Oxford University Press, 2010), Chapter 3, Section 3.6, [ISBN 978-0-19-850625-6](https://global.oup.com/academic/product/elasticity-and-geometry-9780198506256).
