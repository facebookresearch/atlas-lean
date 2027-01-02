# Axisymmetric modes of the swirling-flow boundary-value problem are neutral when the Rayleigh discriminant is nonnegative

Here an axisymmetric normal mode of an inviscid swirling flow between two coaxial cylinders is, by definition, a solution with a nonzero growth rate of the boundary-value problem below. Its derivation from the linearised Euler equations is not part of the formalised statement.

Let $0 < R_1 < R_2$, let $\Omega : \mathbb{R} \to \mathbb{R}$, the angular velocity, be continuously differentiable on $[R_1, R_2]$, let $k$ be a real number, the axial wavenumber, possibly zero, and let $s \neq 0$ be a complex number, the growth rate. The Rayleigh discriminant is

$$\Phi(r) = \frac{1}{r^3} \frac{d}{dr}\bigl(r^4 \Omega(r)^2\bigr),$$

with the derivative taken within $[R_1, R_2]$, so one-sided at $R_1$ and $R_2$. Since $R_1 > 0$, the axis $r = 0$ lies outside $[R_1, R_2]$. An axisymmetric normal mode is a function $u : \mathbb{R} \to \mathbb{C}$, the amplitude of the radial velocity, that is twice continuously differentiable on $[R_1, R_2]$, is not identically zero there, satisfies $u(R_1) = u(R_2) = 0$, and satisfies

$$s^2 \left(u'' + \frac{u'}{r} - \frac{u}{r^2} - k^2 u\right) = k^2\,\Phi\,u$$

at every point $r$ of $[R_1, R_2]$, with the derivatives taken within $[R_1, R_2]$.

If $\Phi(r) \ge 0$ for every $r \in [R_1, R_2]$, then every such mode has $\operatorname{Re} s = 0$.

## Background

- [Circular Couette flow between rotating cylinders](circular-couette-flow-between-rotating-cylinders.md): a steady viscous rotating flow between two coaxial cylinders.

## Sources

- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press, 2004 (not read; unverified).
