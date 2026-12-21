# Energy partition and flux for a single travelling plane sound wave

In a uniform ideal gas at rest, let $\rho_0>0$ be the equilibrium density and $c>0$ the adiabatic sound speed. Use linear acoustics without viscosity, heat transfer, body forces or mass sources. Let the unit vector $\mathbf n\in\mathbb R^3$ give the direction of travel. For position $x\in\mathbb R^3$ and time $t\in\mathbb R$, write $u=U(\mathbf n\cdot x-ct)$ with a real $C^1$ profile $U$ on $\mathbb R$.

Use the [progressive-wave normalisation](speed-of-sound-in-an-ideal-gas.md): the particle velocity is $u\mathbf n$ and the pressure perturbation is $\rho_0 c u$, with no added constant. Then the kinetic and compressional energy densities $K,W$ agree at every point. Their common value and the instantaneous flux $\mathbf I$ are

$$
K=W=\frac{\rho_0 u^2}{2},\qquad
\mathbf I=\rho_0 c u^2\mathbf n.
$$

## Depends on

- [Speed of sound in an ideal gas](speed-of-sound-in-an-ideal-gas.md): the pressure–velocity relation along the propagation axis, with the offset fixed.
- [Local conservation of acoustic energy](local-conservation-of-acoustic-energy.md): the two densities and the flux, without averaging over a period.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

None.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 277 (8)–(11), p. 477, Art. 279 (4)–(6), p. 479, and Art. 280 (1)–(4) and the equality following (4), pp. 479–480. The densities are the integrands with $s=u/c$ for the forward wave. Only the quadratic acoustic terms are used, not the full work of the ambient pressure.
- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://sjoerdr.win.tue.nl/papers/boek.pdf#page=24), Eindhoven University of Technology, 6 September 2026, §2.2.2, (2.21), p. 15, and §2.7.2, (2.80a)–(2.80b), p. 31. The profile here gives velocity rather than pressure: their $f$ is $\rho_0 c U$ in the density and flux formulas.
