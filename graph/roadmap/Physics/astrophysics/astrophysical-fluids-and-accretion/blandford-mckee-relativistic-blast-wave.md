# Blandford–McKee ultrarelativistic blast wave

An impulsive, energy-conserving explosion that drives an ultrarelativistic spherical shock into a cold uniform medium has a self-similar structure, the relativistic analogue of the Sedov–Taylor solution. Blandford and McKee found the profiles in closed power-law form in the similarity variable and the law relating shock Lorentz factor, energy and time.

Setting: special-relativistic perfect-fluid dynamics in units with $c = 1$; upstream medium at rest, cold, with uniform proper number density $n_1$ and enthalpy density $w_1 = n_1 m$; downstream equation of state $p = e/3$; spherical shock at radius $R(t) \approx t$ with Lorentz factor $\Gamma(t) \gg 1$; adiabatic flow with constant total energy $E$; results hold to leading order in $\Gamma^{-2}$.

**Theorem (Blandford–McKee 1976).** Immediately behind the shock the fluid Lorentz factor $\gamma_2$, proper energy density $e_2$ and lab-frame number density satisfy

$$
\gamma_2^2 = \frac{1}{2}\Gamma^2, \qquad e_2 = 2\Gamma^2 w_1, \qquad \gamma_2 n_2 = 2\Gamma^2 n_1 .
$$

For an impulsive adiabatic explosion, $\Gamma^2 = \frac{17E}{8\pi w_1 t^3}$, and with $\chi = (1 + 8\Gamma^2)(1 - r/t)$ the flow for $\chi \ge 1$ is

$$
p = \frac{2}{3}w_1\Gamma^2\chi^{-17/12}, \qquad \gamma^2 = \frac{1}{2}\Gamma^2\chi^{-1}, \qquad \gamma n = 2n_1\Gamma^2\chi^{-7/4}.
$$

## Depends on

- [Rankine–Hugoniot jump condition for hyperbolic systems](../../fluid-mechanics/oblique-shock-waves/rankine-hugoniot-jump-condition-for-hyperbolic-systems.md)

## Proof depends on

- [Rankine–Hugoniot jump condition for hyperbolic systems](../../fluid-mechanics/oblique-shock-waves/rankine-hugoniot-jump-condition-for-hyperbolic-systems.md)
- [Sedov–Taylor self-similar blast wave](sedov-taylor-self-similar-blast-wave.md)

## Expansion

1. Write the conservation laws of special-relativistic hydrodynamics for a perfect fluid in spherical symmetry.
2. Derive the relativistic jump conditions across a shock and take the limit of a cold upstream and $\Gamma \gg 1$.
3. Introduce the ansatz $\Gamma^2 \propto t^{-m}$ and the similarity variable $\chi = (1 - r/t)\left[1 + 2(m+1)\Gamma^2\right]$, and expand the equations to leading order in $\Gamma^{-2}$.
4. Integrate the resulting ODEs in closed form for the adiabatic case and verify the boundary values at $\chi = 1$.
5. Compute the total energy integral and show that it is time independent exactly when $m = 3$, which fixes the constant $17/(8\pi)$.

## Sources

- R. D. Blandford and C. F. McKee, "Fluid dynamics of relativistic blast waves", Physics of Fluids 19 (1976), 1130–1138, doi:10.1063/1.861619. Jump conditions, similarity variable and the impulsive adiabatic solution.
