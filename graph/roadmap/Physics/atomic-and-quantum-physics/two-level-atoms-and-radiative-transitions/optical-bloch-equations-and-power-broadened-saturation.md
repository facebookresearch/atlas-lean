# Optical Bloch equations and power-broadened steady-state saturation

Adding longitudinal decay $\Gamma > 0$ and transverse dephasing $\gamma_\perp \ge \Gamma/2$ to the rotating-frame two-level Bloch equations yields a unique steady-state excited population strictly below $1/2$ with a power-broadened Lorentzian lineshape.

**Theorem.** Let real Rabi frequency $\Omega \in \mathbb{R}$, laser detuning $\Delta \in \mathbb{R}$, population decay rate $\Gamma = 1/T_1 > 0$, and coherence decay rate $\gamma_\perp = 1/T_2 \ge \Gamma/2 > 0$ (required for complete positivity of the Lindblad dissipator; purely radiative decay has $\gamma_\perp = \Gamma/2$). Consider the rotating-frame **optical Bloch equations** for the Bloch vector $(u, v, w) \in \mathbb{R}^3$ (where $w = \rho_{ee} - \rho_{gg} = 2\rho_{ee} - 1$ is the population inversion):

$$
\dot u = \Delta\,v - \gamma_\perp u, \qquad \dot v = -\Delta\,u - \Omega\,w - \gamma_\perp v, \qquad \dot w = \Omega\,v - \Gamma(w + 1).
$$

**1. Unique steady-state solution.** The coefficient matrix has nonzero determinant $-(\Gamma(\Delta^2 + \gamma_\perp^2) + \Omega^2\gamma_\perp) < 0$ and therefore admits a unique equilibrium $(u_{\mathrm{ss}}, v_{\mathrm{ss}}, w_{\mathrm{ss}})$:

$$
u_{\mathrm{ss}} = \frac{\Delta\,\Omega}{\Delta^2 + \gamma_\perp^2 + \Omega^2\gamma_\perp/\Gamma}, \qquad v_{\mathrm{ss}} = \frac{\gamma_\perp\,\Omega}{\Delta^2 + \gamma_\perp^2 + \Omega^2\gamma_\perp/\Gamma}, \qquad w_{\mathrm{ss}} = -\frac{\Delta^2 + \gamma_\perp^2}{\Delta^2 + \gamma_\perp^2 + \Omega^2\gamma_\perp/\Gamma}.
$$

**2. Saturation bound and power broadening.** The steady-state excited-state population $\rho_{ee}^{\mathrm{ss}} = (1 + w_{\mathrm{ss}})/2$ equals

$$
\rho_{ee}^{\mathrm{ss}}(\Delta) = \frac{1}{2}\frac{\Omega^2\gamma_\perp/\Gamma}{\Delta^2 + \gamma_\perp^2\big(1 + \Omega^2/(\Gamma\gamma_\perp)\big)}.
$$

Consequently $0 \le \rho_{ee}^{\mathrm{ss}}(\Delta) < \frac{1}{2}$ for all $\Omega, \Delta \in \mathbb{R}$ (no steady-state population inversion in a driven two-level atom), $\rho_{ee}^{\mathrm{ss}}(0) \to \frac{1}{2}$ as $|\Omega| \to \infty$, and as a function of detuning $\Delta$ the fluorescence rate $\Gamma\rho_{ee}^{\mathrm{ss}}(\Delta)$ is a Lorentzian with power-broadened half-width $\gamma_{\mathrm{eff}} = \gamma_\perp\sqrt{1 + s_0}$ where $s_0 = \Omega^2/(\Gamma\gamma_\perp)$ (for purely radiative decay $\gamma_\perp = \Gamma/2$, $s_0 = 2\Omega^2/\Gamma^2$).

## Context

Cornerstone of laser spectroscopy, Doppler laser cooling, and optical-pumping saturation lineshapes; shows why two-level steady-state pumping saturates below $1/2$ and why intense drive broadens atomic resonances.

## Depends on

- [Bloch sphere representation and unitary torque equation of a two-level atom](bloch-sphere-and-unitary-two-level-precession.md)

## Proof depends on

- [Bloch sphere representation and unitary torque equation of a two-level atom](bloch-sphere-and-unitary-two-level-precession.md)

## Expansion

Setting $\dot u = \dot v = \dot w = 0$: the first equation gives $u = (\Delta/\gamma_\perp)v$; substituting into the second gives $(\Delta^2/\gamma_\perp + \gamma_\perp)v = -\Omega w$, so $v = -\frac{\gamma_\perp\Omega}{\Delta^2 + \gamma_\perp^2}w$. Inserting $v$ into $\Omega v = \Gamma(w + 1)$ gives a scalar linear equation for $w_{\mathrm{ss}}$ with strictly positive coefficient, solving uniquely for $w_{\mathrm{ss}}$ and $\rho_{ee}^{\mathrm{ss}} = (1 + w_{\mathrm{ss}})/2$. Strict inequality $\rho_{ee}^{\mathrm{ss}} < 1/2$ holds because $\Delta^2 + \gamma_\perp^2 \ge \gamma_\perp^2 > 0$.

## Sources

- C. J. Foot, *Atomic Physics* (Oxford University Press, 2005), Section 7.5, Eqs. (7.66)–(7.80), pp. 140–144.
- R. Loudon, *The Quantum Theory of Light*, 3rd ed. (Oxford University Press, 2000), Chapter 2, Sections 2.7–2.9.
- H. J. Metcalf and P. van der Straten, *Laser Cooling and Trapping* (Springer, 1999), Chapter 2, [doi.org](https://doi.org/10.1007/978-1-4612-1470-0).
