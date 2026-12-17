# Prandtl two-dimensional laminar boundary-layer equations

At high Reynolds number $\mathrm{Re} \gg 1$, rescaling the wall-normal coordinate by $\mathrm{Re}^{-1/2}$ reduces the steady two-dimensional incompressible Navier–Stokes equations to Prandtl's parabolic boundary-layer system with constant pressure across the layer.

Let $L, U_0, \rho, \nu > 0$, $\mathrm{Re} = U_0 L / \nu \gg 1$, and let $U_e \in C^1((0, L]; (0, \infty))$ be a prescribed outer inviscid tangential speed along a flat solid wall $y = 0$ with outer Bernoulli pressure gradient $p_e'(x) = -\rho U_e(x) U_e'(x)$. Introducing the boundary-layer scaling $X = x/L$, $Y = \mathrm{Re}^{1/2}(y/L)$, $U = u/U_0$, and $V = \mathrm{Re}^{1/2}(v/U_0)$ into the steady two-dimensional incompressible Navier–Stokes equations and retaining leading-order terms as $\mathrm{Re} \to \infty$ defines the **steady Prandtl boundary-layer equations** on $(0, L] \times (0, \infty)$:

$$
\frac{\partial u}{\partial x} + \frac{\partial v}{\partial y} = 0,
$$

$$
u\frac{\partial u}{\partial x} + v\frac{\partial u}{\partial y} = U_e(x)U_e'(x) + \nu\frac{\partial^2 u}{\partial y^2}, \qquad \frac{\partial p}{\partial y} = 0.
$$

These equations are paired with the **no-slip and impermeability wall conditions** and **outer matching condition**:

$$
u(x, 0) = 0, \qquad v(x, 0) = 0, \qquad \lim_{y \to \infty} u(x, y) = U_e(x) \quad (x > 0).
$$

Because streamwise diffusion $\nu\partial_{xx} u$ is $O(\mathrm{Re}^{-1})$ relative to wall-normal diffusion $\nu\partial_{yy} u$, the momentum equation is parabolic in the downstream coordinate $x$, and the wall-normal momentum balance simplifies to $\partial_y p = 0$, transmitting the outer pressure $p_e(x)$ unchanged through the thin layer of thickness $\delta(x) = O(L\,\mathrm{Re}^{-1/2})$.

## Context

Prandtl's 1904 asymptotic resolution of d'Alembert's paradox at high Reynolds number: an $O(\mathrm{Re}^{-1/2})$ viscous shear layer reconciles the outer inviscid slip velocity $U_e(x)$ with no-slip at the wall.

## Depends on

- [Nondimensionalization of the incompressible Navier–Stokes equations and Reynolds-number scaling](navier-stokes-nondimensionalization-and-reynolds-number.md)
- [The Bernoulli head is constant along a streamline](../../inviscid-flow/bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md)

## Proof depends on

None.

## Expansion

Substitute the stretched variables $(X, Y, U, V)$ into the dimensionless 2D Navier–Stokes equations; continuity stays $\partial_X U + \partial_Y V = 0$ identically, $y$-momentum gives $\partial_Y P = O(\mathrm{Re}^{-1})$, and $x$-momentum becomes

$$
U\partial_X U + V\partial_Y U = -\partial_X P + \partial_{YY} U + \mathrm{Re}^{-1}\partial_{XX} U.
$$

Dropping $O(\mathrm{Re}^{-1})$ terms yields the Prandtl system.

## Sources

- L. Prandtl, "Über Flüssigkeitsbewegung bei sehr kleiner Reibung", *Verhandlungen des III. Internationalen Mathematiker-Kongresses, Heidelberg 1904* (Teubner, 1905), pp. 484–491.
- H. Schlichting and K. Gersten, *Boundary-Layer Theory*, 9th ed. (Springer, 2017), Chapter 6, Sections 6.1–6.2, [doi.org](https://doi.org/10.1007/978-3-662-52919-5).
- R. L. Panton, *Incompressible Flow*, 4th ed. (Wiley, 2013), Chapter 17.
