# Sedov–Taylor self-similar blast wave

An instantaneous point release of energy into a cold uniform gas drives a strong spherical shock whose motion depends only on the energy, the ambient density and time. Dimensional analysis fixes the scaling law of the shock radius, and the Euler equations reduce to ordinary differential equations that Sedov integrated in closed form.

Setting: compressible inviscid ideal gas with constant adiabatic index $\gamma>1$; ambient state at rest with uniform density $\rho_0>0$ and negligible pressure; energy $E>0$ released at the origin at $t=0$; spherically symmetric flow for $t>0$; the shock is strong, so the Rankine–Hugoniot conditions take their limiting form.

**Theorem (Sedov 1946; Taylor 1950).** The spherically symmetric Euler equations admit a self-similar solution with shock radius

$$
R(t) = \xi_0(\gamma)\left(\frac{E t^2}{\rho_0}\right)^{1/5},
$$

and, with $\xi = r/R(t)$ and $\dot R = \frac{2R}{5t}$, velocity $u = \dot R\,U(\xi)$, density $\rho = \rho_0\,\Omega(\xi)$ and pressure $p = \rho_0 \dot R^2\,\Pi(\xi)$ on $0\le \xi \le 1$. The profiles solve a first-order autonomous ODE system with boundary values at $\xi = 1$

$$
U(1) = \frac{2}{\gamma+1}, \qquad \Omega(1) = \frac{\gamma+1}{\gamma-1}, \qquad \Pi(1) = \frac{2}{\gamma+1},
$$

the system has an energy integral that yields Sedov's closed-form algebraic solution, and $\xi_0(\gamma)$ is fixed uniquely by

$$
E = \int_0^{R(t)} \left(\frac{1}{2}\rho u^2 + \frac{p}{\gamma-1}\right) 4\pi r^2\,dr .
$$

For $\gamma = 7/5$ one has $\xi_0 \approx 1.033$.

## Depends on

- [Rankine–Hugoniot jump condition for hyperbolic systems](../../fluid-mechanics/oblique-shock-waves/rankine-hugoniot-jump-condition-for-hyperbolic-systems.md)
- [Prandtl relation and Hugoniot adiabat for normal shocks](../../fluid-mechanics/oblique-shock-waves/prandtl-relation-and-hugoniot-adiabat-for-normal-shocks.md)

## Proof depends on

- [Rankine–Hugoniot jump condition for hyperbolic systems](../../fluid-mechanics/oblique-shock-waves/rankine-hugoniot-jump-condition-for-hyperbolic-systems.md)

## Expansion

1. Show by dimensional analysis that $E$, $\rho_0$ and $t$ admit a single length scale, giving $R \propto (Et^2/\rho_0)^{1/5}$.
2. Derive the strong-shock jump conditions from the Rankine–Hugoniot relations in the limit of zero upstream pressure.
3. Substitute the self-similar ansatz to obtain the ODE system for $(U,\Omega,\Pi)$.
4. Prove that total energy inside the shock is constant in time and use it to obtain an algebraic first integral of the ODE system.
5. Integrate the remaining quadratures to obtain Sedov's closed-form solution and check regularity at the centre.
6. Evaluate the energy integral to determine $\xi_0(\gamma)$, and compute it numerically for $\gamma = 7/5$.

## Sources

- L. I. Sedov, "Propagation of strong shock waves", Journal of Applied Mathematics and Mechanics (Prikladnaya Matematika i Mekhanika) 10 (1946), 241–250. Closed-form solution.
- G. I. Taylor, "The formation of a blast wave by a very intense explosion. I. Theoretical discussion", Proceedings of the Royal Society of London A 201 (1950), 159–174, doi:10.1098/rspa.1950.0049. Similarity reduction and numerical value of the constant.
- Ya. B. Zel'dovich and Yu. P. Raizer, Physics of Shock Waves and High-Temperature Hydrodynamic Phenomena, Dover, Mineola NY, 2002, ISBN 978-0-486-42002-8. Chapter on self-similar motions, strong explosion problem.
