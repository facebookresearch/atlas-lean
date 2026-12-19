# Von Kármán momentum integral equation and Blasius flat-plate skin friction

Integrating Prandtl's boundary-layer momentum equation across $y \in [0, \infty)$ yields the von Kármán momentum integral equation linking wall shear stress to momentum thickness $\theta(x)$, which for the Blasius plate gives local skin friction $c_f(x) = 2f''(0)/\sqrt{\mathrm{Re}_x}$.

**Theorem.** Let $(u, v)$ be a smooth solution of the steady two-dimensional Prandtl boundary-layer equations on $(0, L] \times [0, \infty)$ with outer speed $U_e(x) > 0$ such that $U_e(x) - u(x, y)$ and its derivatives decay rapidly enough as $y \to \infty$ for the improper integrals below to converge and allow differentiation under the integral sign. Define the **displacement thickness** $\delta^*(x)$, **momentum thickness** $\theta(x)$, **shape factor** $H(x)$, and **wall shear stress** $\tau_w(x)$ by

$$
\delta^*(x) = \int_0^\infty \left(1 - \frac{u(x, y)}{U_e(x)}\right)dy, \qquad \theta(x) = \int_0^\infty \frac{u(x, y)}{U_e(x)}\left(1 - \frac{u(x, y)}{U_e(x)}\right)dy,
$$

$$
H(x) = \frac{\delta^*(x)}{\theta(x)} \quad (\theta(x) > 0), \qquad \tau_w(x) = \mu\frac{\partial u}{\partial y}(x, 0).
$$

**1. Von Kármán momentum integral equation.** For every $x \in (0, L]$,

$$
\frac{d\theta}{dx} + \big(2 + H(x)\big)\frac{\theta(x)}{U_e(x)}\frac{dU_e}{dx} = \frac{\tau_w(x)}{\rho U_e(x)^2}.
$$

**2. Blasius flat-plate identities.** For the Blasius flat-plate solution ($U_e \equiv U_\infty > 0$, $\mathrm{Re}_x = U_\infty x / \nu > 0$), $dU_e/dx = 0$ and the momentum integral equation reduces to $d\theta/dx = \tau_w/(\rho U_\infty^2)$, giving exact closed identities in terms of the unique Blasius wall curvature $f''(0) \approx 0.332057$:

$$
\theta(x) = 2 f''(0)\sqrt{\frac{\nu x}{U_\infty}}, \qquad c_f(x) := \frac{\tau_w(x)}{\frac{1}{2}\rho U_\infty^2} = \frac{2 f''(0)}{\sqrt{\mathrm{Re}_x}}, \qquad C_D(L) := \frac{1}{L}\int_0^L c_f(x)\,dx = \frac{4 f''(0)}{\sqrt{\mathrm{Re}_L}}.
$$

## Context

Connects the local differential boundary-layer solution to the integrated aerodynamic skin-friction drag on a flat plate and provides the basis for integral boundary-layer methods with pressure gradients.

## Depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md)
- [Blasius similarity reduction for the flat-plate boundary layer](blasius-similarity-reduction.md)

## Proof depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md)
- [Blasius similarity reduction for the flat-plate boundary layer](blasius-similarity-reduction.md)
- [The Blasius boundary-value problem has exactly one solution](blasius-boundary-value-problem-has-exactly-one-solution.md)

## Expansion

Subtract continuity multiplied by $U_e - u$ from the Prandtl momentum equation to obtain

$$
\partial_x\big(u(U_e - u)\big) + \partial_y\big(v(U_e - u)\big) + U_e'(U_e - u) = -\nu\partial_{yy} u.
$$

Integrating over $y \in [0, \infty)$ eliminates the $\partial_y$ term via $v(x,0) = 0$ and $u \to U_e$, leaving

$$
\frac{d}{dx}(U_e^2\theta) + U_e U_e'\delta^* = \nu\partial_y u(x, 0) = \frac{\tau_w}{\rho},
$$

which divides by $U_e^2$ to give the von Kármán equation. For Blasius, $ff'' = -2f'''$ and integration by parts give $\int_0^\infty f'(1 - f')\,d\eta = 2f''(0)$.

## Sources

- T. von Kármán, "Über laminare und turbulente Reibung", *Zeitschrift für Angewandte Mathematik und Mechanik* 1, 233–252 (1921), [doi.org](https://doi.org/10.1002/zamm.19210010401).
- H. Schlichting and K. Gersten, *Boundary-Layer Theory*, 9th ed. (Springer, 2017), Section 7.6.1, p. 191, [doi.org](https://doi.org/10.1007/978-3-662-52919-5).
