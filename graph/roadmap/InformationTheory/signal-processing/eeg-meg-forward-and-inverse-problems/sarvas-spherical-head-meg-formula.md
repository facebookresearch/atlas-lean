# Sarvas closed-form MEG formula for a spherically symmetric head

Outside a spherically symmetric layered volume conductor, the MEG magnetic field of an interior current dipole is completely independent of the radial conductivity profile and is given in closed form by Sarvas's algebraic formula.

**Theorem (Sarvas 1987).** Let $\Omega = \{x \in \mathbb{R}^3 : \|x\|_2 < R\}$ ($R > 0$) be a spherically symmetric piecewise-homogeneous volume conductor whose conductivity $\sigma(x) = \sigma(\|x\|_2) > 0$ depends only on radius ($\sigma = 0$ for $\|x\|_2 > R$). Let $(r_0, q) \in \Omega \times \mathbb{R}^3$ be a current dipole with $\|r_0\|_2 < R$, and let $r \in \mathbb{R}^3$ be an exterior sensor location with $\|r\|_2 > R$. Put $a = r - r_0$, $a_n = \|a\|_2 > 0$, $r_n = \|r\|_2 > R$, and define

$$
F(r, r_0) = a_n\bigl(r_n a_n + r_n^2 - r_0 \cdot r\bigr),
$$

$$
\nabla_r F(r, r_0) = \left(\frac{a_n^2}{r_n} + \frac{a \cdot r}{a_n} + 2 a_n + 2 r_n\right) r - \left(a_n + 2 r_n + \frac{a \cdot r}{a_n}\right) r_0.
$$

Then $F(r, r_0) > 0$, the exterior magnetic field $B(r)$ is **independent of the radial conductivity profile** $\sigma(\|x\|_2)$, satisfies $\nabla \cdot B = 0$, $\nabla \times B = 0$, and $B(r) \cdot r = B_\infty(r) \cdot r$, and equals

$$
B(r) = \frac{\mu_0}{4\pi\,F(r, r_0)^2}\Bigl(F(r, r_0)\,(q \times r_0) - \bigl((q \times r_0) \cdot r\bigr)\,\nabla_r F(r, r_0)\Bigr).
$$

**Proof sketch.** Because every interface $S_j$ is a concentric sphere with radial normal $n(r') = r' / \|r'\|_2$, taking the dot product of Geselowitz's magnetic formula with $r$ gives $(n(r') \times (r - r')) \cdot r = 0$ on every sphere $S_j$, eliminating all volume-current surface integrals from the radial component: $B(r) \cdot r = B_\infty(r) \cdot r = -\frac{\mu_0}{4\pi}(q \times r_0 \cdot r) / a_n^3$. In the current-free exterior $\|r\|_2 > R$, $B = -\mu_0 \nabla U$ for a harmonic magnetic scalar potential $U$ decaying at infinity, uniquely determined by integrating $r \cdot \nabla U = -B_\infty(r) \cdot r / \mu_0$ along the radial ray $t \mapsto t r$ ($t \in [1, \infty)$), yielding $U(r) = -\frac{1}{4\pi}\frac{(q \times r_0) \cdot r}{F(r, r_0)}$. Taking $-\mu_0 \nabla_r U$ produces Sarvas's formula. Positivity of $F$ holds because $r_n^2 - r_0 \cdot r \ge r_n(r_n - \|r_0\|_2) > 0$ whenever $\|r_0\|_2 < R < \|r\|_2$.

## Depends on

- [Equivalent current dipole and infinite-homogeneous-medium fields](current-dipole-forward-potential-and-infinite-field.md)

## Proof depends on

- [Equivalent current dipole and infinite-homogeneous-medium fields](current-dipole-forward-potential-and-infinite-field.md)

## Related topics

- [Geselowitz formula for the magnetic field outside a piecewise-homogeneous conductor](geselowitz-magnetic-field-formula.md): the general formula, stated for a smooth primary current; the dipole case used here is not covered there.

## Sources

- J. Sarvas, "Basic mathematical and electromagnetic concepts of the biomagnetic inverse problem", *Physics in Medicine and Biology* 32(1) (1987), 11–22, Section 4, Equations (24)–(25), [doi:10.1088/0031-9155/32/1/004](https://doi.org/10.1088/0031-9155/32/1/004).
- M. Hämäläinen et al., "Magnetoencephalography — theory, instrumentation, and applications", *Reviews of Modern Physics* 65(2) (1993), 413–497, Section IV.B, Equation (27), [doi:10.1103/RevModPhys.65.413](https://doi.org/10.1103/RevModPhys.65.413).
