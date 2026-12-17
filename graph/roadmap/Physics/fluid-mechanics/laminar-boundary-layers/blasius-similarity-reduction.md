# Blasius similarity reduction for the flat-plate boundary layer

For uniform outer flow $U_e(x) = U_\infty > 0$ over a semi-infinite flat plate $x > 0$, introducing the similarity variable $\eta = y\sqrt{U_\infty/(\nu x)}$ and stream function $\psi = \sqrt{\nu U_\infty x}\,f(\eta)$ reduces Prandtl's PDE system identically to the Blasius ODE $f''' + \frac{1}{2}ff'' = 0$.

**Theorem.** Let $U_\infty > 0$ and $\nu > 0$, and consider the zero-pressure-gradient Prandtl boundary-layer equations on $x > 0$, $y > 0$ with $U_e(x) \equiv U_\infty$ (so $U_e' \equiv 0$). For any $f \in C^3([0, \infty);\mathbb{R})$, define the similarity coordinate $\eta(x, y) = y\sqrt{\frac{U_\infty}{\nu x}}$ and the stream function

$$
\psi(x, y) = \sqrt{\nu U_\infty x}\,f(\eta),
$$

with velocity components $u = \partial_y\psi$ and $v = -\partial_x\psi$:

$$
u(x, y) = U_\infty f'(\eta), \qquad v(x, y) = \frac{1}{2}\sqrt{\frac{\nu U_\infty}{x}}\,\big(\eta f'(\eta) - f(\eta)\big).
$$

Then $(u, v)$ automatically satisfies continuity $\partial_x u + \partial_y v = 0$, and satisfies the Prandtl momentum equation $u\partial_x u + v\partial_y u = \nu\partial_{yy} u$ on $(0, \infty)^2$ together with the wall and far-field boundary conditions $u(x,0)=v(x,0)=0$ and $\lim_{y\to\infty} u(x,y) = U_\infty$ if and only if $f$ solves the **Blasius boundary-value problem**:

$$
f'''(\eta) + \frac{1}{2}f(\eta)f''(\eta) = 0 \quad (\eta \ge 0), \qquad f(0) = f'(0) = 0, \qquad \lim_{\eta \to \infty} f'(\eta) = 1.
$$

In particular, by uniqueness of the Blasius solution, the wall shear stress $\tau_w(x) = \mu\,\partial_y u(x, 0)$ equals

$$
\tau_w(x) = \rho U_\infty^2 f''(0)\sqrt{\frac{\nu}{U_\infty x}}.
$$

## Context

Connects the two-dimensional Prandtl boundary-layer PDE directly to the ordinary differential equation solved in the Blasius existence and uniqueness theorem.

## Depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md)
- [The Blasius boundary-value problem has exactly one solution](blasius-boundary-value-problem-has-exactly-one-solution.md)

## Proof depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md)
- [The Blasius boundary-value problem has exactly one solution](blasius-boundary-value-problem-has-exactly-one-solution.md)

## Expansion

Compute $\partial_x \eta = -\eta/(2x)$ and $\partial_y \eta = \sqrt{U_\infty/(\nu x)}$. Then $\partial_x u = -\frac{U_\infty\eta}{2x}f''(\eta)$, $\partial_y u = U_\infty\sqrt{\frac{U_\infty}{\nu x}}f''(\eta)$, and $\nu\partial_{yy} u = \frac{U_\infty^2}{x}f'''(\eta)$. Combining $u\partial_x u + v\partial_y u$ cancels the $\eta f' f''$ terms identically and leaves $-\frac{U_\infty^2}{2x}f(\eta)f''(\eta)$, so momentum balance holds iff $f''' + \frac{1}{2}ff'' = 0$.

## Sources

- H. Blasius, "Grenzschichten in Flüssigkeiten mit kleiner Reibung", *Zeitschrift für Mathematik und Physik* 56, 1–37 (1908).
- H. Schlichting and K. Gersten, *Boundary-Layer Theory*, 9th ed. (Springer, 2017), Section 6.5, pp. 156–164, [doi.org](https://doi.org/10.1007/978-3-662-52919-5).
