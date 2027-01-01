# Chandrasekhar's dynamical friction theorem

A massive body moving through a sea of lighter stars is decelerated by the cumulative effect of two-body gravitational encounters. Chandrasekhar's formula gives the mean deceleration in terms of the mass and speed of the body and the density of field stars moving slower than it.

Setting: A test body of mass $M$ moves with velocity $\mathbf v_M\neq0$ and speed $v_M$ through an infinite homogeneous background of field stars of mass $m$ with isotropic velocity distribution $f(v_m)$, normalized so that the number density is $n=4\pi\int_0^\infty f(v_m)v_m^2\,dv_m$. Encounters are treated as independent two-body hyperbolic encounters with impact parameters up to $b_{\max}$, and the Coulomb logarithm $\ln\Lambda$ with $\Lambda=b_{\max}v_{\mathrm{typ}}^2/(G(M+m))\gg1$ is treated as velocity-independent, neglecting terms of relative order $1/\ln\Lambda$.

**Theorem (Chandrasekhar 1943).** Under these hypotheses the mean acceleration of the test body is

$$
\frac{d\mathbf v_M}{dt}=-16\pi^2G^2m(M+m)\ln\Lambda\,\frac{\mathbf v_M}{v_M^3}\int_0^{v_M}f(v_m)v_m^2\,dv_m,
$$

so only field stars slower than the test body contribute. For a Maxwellian background with dispersion $\sigma$ and mass density $\rho=nm$, and $M\gg m$, replacing $M+m$ by $M$ gives the approximation

$$
\frac{d\mathbf v_M}{dt}\approx-\frac{4\pi G^2M\rho\ln\Lambda}{v_M^3}\left[\mathrm{erf}(X)-\frac{2X}{\sqrt\pi}e^{-X^2}\right]\mathbf v_M,\qquad X=\frac{v_M}{\sqrt2\,\sigma}.
$$

## Depends on

- [Shell theorem](../../classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Proof depends on

- [Shell theorem](../../classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Expansion

1. Solve the two-body Kepler problem for a hyperbolic encounter and compute the velocity change of the test body parallel and perpendicular to its initial relative velocity.
2. Integrate the parallel change over impact parameters up to $b_{\max}$ to obtain the mean drag from field stars with a given velocity, producing the factor $\ln(1+\Lambda^2)/2\approx\ln\Lambda$.
3. Average over an isotropic distribution of field-star velocities and use the shell-theorem-type identity for the velocity-space integral to show that only $v_m< v_M$ contributes.
4. Evaluate the integral for a Maxwellian to obtain the error-function form.
5. State the approximation error of replacing the velocity-dependent logarithm by a constant.

## Sources

- S. Chandrasekhar, "Dynamical friction. I. General considerations: the coefficient of dynamical friction," The Astrophysical Journal 97 (1943), 255–262. DOI: 10.1086/144517.
- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 8.1 "Dynamical friction" (Chandrasekhar's formula and its validity).
