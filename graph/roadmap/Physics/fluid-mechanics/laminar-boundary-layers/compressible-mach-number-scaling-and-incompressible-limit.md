# Mach-number scaling of density fluctuations and the incompressible limit

In steady isentropic barotropic flow with characteristic speed $U$ and ambient sound speed $c_0 > 0$, Bernoulli's relation implies that relative density variations scale quadratically with the Mach number $\mathrm{Ma} = U/c_0$, justifying the incompressible limit as $\mathrm{Ma} \to 0$.

**Theorem.** Let $p = P(\rho)$ be a $C^2$ barotropic equation of state on an open interval containing a positive reference density $\rho_0 > 0$, with positive reference sound speed $c_0 = \sqrt{P'(\rho_0)} > 0$. Consider a steady smooth inviscid barotropic flow with no body force along a streamline connecting a stagnation state $(\rho_0, p_0, \mathbf{u} = \mathbf{0})$ to a moving state $(\rho, p, \mathbf{u})$ with speed $U = |\mathbf{u}|$ and **Mach number** $\mathrm{Ma} = U/c_0 \ge 0$.

**1. Barotropic Bernoulli identity.** Along the streamline, the specific enthalpy $h(\rho) = \int_{\rho_0}^\rho \frac{P'(r)}{r}\,dr$ satisfies

$$
\frac{1}{2}U^2 + \int_{\rho_0}^{\rho} \frac{P'(r)}{r}\,dr = 0.
$$

**2. Quadratic Mach-number scaling.** For small Mach number $\mathrm{Ma} \to 0^+$, expanding $h(\rho)$ around $\rho_0$ yields

$$
\frac{\rho - \rho_0}{\rho_0} = -\frac{1}{2}\mathrm{Ma}^2 + O(\mathrm{Ma}^4), \qquad \frac{p - p_0}{\rho_0 c_0^2} = -\frac{1}{2}\mathrm{Ma}^2 + O(\mathrm{Ma}^4).
$$

For a calorically perfect gas with ratio of specific heats $\gamma > 1$ and $\mathrm{Ma}^2 < 2/(\gamma - 1)$, this follows directly from the exact stagnation-Mach isentropic density identity

$$
\frac{\rho}{\rho_0} = \left(1 - \frac{\gamma - 1}{2}\mathrm{Ma}^2\right)^{1/(\gamma - 1)} = 1 - \frac{1}{2}\mathrm{Ma}^2 + \frac{2 - \gamma}{8}\mathrm{Ma}^4 + O(\mathrm{Ma}^6)
$$

(equivalently, in terms of the local Mach number $M = U/c$, the stagnation density ratio $(1 + \frac{\gamma - 1}{2}M^2)^{-1/(\gamma - 1)}$ expands as $1 - \frac{1}{2}M^2 + \frac{\gamma}{8}M^4 + O(M^6)$).

Consequently, steady continuity $\nabla\cdot(\rho\mathbf{u}) = 0$ reduces to $\nabla\cdot\mathbf{u} = O(\mathrm{Ma}^2\,U/L)$ as $\mathrm{Ma} \to 0$ (in unsteady flow with characteristic frequency $\omega$, incompressibility additionally requires the acoustic compactness condition $\omega L / c_0 \ll 1$).

*Formalization note.* The Lean statement makes the setting precise: it considers a family of $C^1$ streamlines parametrized by $s \in [0,1]$, indexed by $\mathrm{Ma} \in [0,\delta)$, with velocities in a finite-dimensional real inner-product space, densities in an interval $(a,b)$ with $0 \le a$, the steady Euler equation projected onto the streamline, and the reference branch $\rho \to \rho_0$ as $\mathrm{Ma} \to 0^+$; all limits are right-hand limits. It states Bernoulli, both normalized variations as $-\mathrm{Ma}^2/2 + O(\mathrm{Ma}^4)$ tending to zero, and the perfect-gas identities and expansions. The divergence estimates are at a fixed point under an extra spatial scale bound on the density gradient and a speed bound, and in unsteady flow also a temporal scale bound with acoustic compactness read as $\omega L/c_0 \to 0$.

## Context

Establishes the quantitative criterion $\mathrm{Ma}^2 \ll 1$ (conventionally $\mathrm{Ma} \lesssim 0.3$, where $\Delta\rho/\rho_0 \lesssim 4.5\%$) for modeling gas flows as incompressible.

## Expansion

Write $h(\rho) = \frac{c_0^2}{\rho_0}(\rho - \rho_0) + O((\rho - \rho_0)^2)$ using $h'(\rho_0) = P'(\rho_0)/\rho_0 = c_0^2/\rho_0 > 0$. By the inverse function theorem, $h(\rho) = -\frac{1}{2}U^2 = -\frac{1}{2}c_0^2\mathrm{Ma}^2$ inverts to $(\rho - \rho_0)/\rho_0 = -\frac{1}{2}\mathrm{Ma}^2 + O(\mathrm{Ma}^4)$. For an ideal gas $P(\rho) = p_0(\rho/\rho_0)^\gamma$, integrating $h(\rho) = -\frac{1}{2}c_0^2\mathrm{Ma}^2$ solves directly to $\rho/\rho_0 = (1 - \frac{\gamma-1}{2}\mathrm{Ma}^2)^{1/(\gamma-1)}$, whose binomial series gives the $(2 - \gamma)/8$ coefficient.

Statement prerequisites:

- [Stagnation density](../perfect-gas-ports/stagnation-density-ratio.md)
- [Speed of sound in an ideal gas](../../waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md)

Proof prerequisites:

- [Stagnation density](../perfect-gas-ports/stagnation-density-ratio.md)
- [Speed of sound in an ideal gas](../../waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md)

## Sources

- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Section 3.6, pp. 164–169, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Section 10, pp. 24–26.
