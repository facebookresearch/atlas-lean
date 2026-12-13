# Mach-number scaling of density fluctuations and the incompressible limit

Along the force-free steady barotropic streamlines from stagnation on the reference branch specified below, relative density variations scale quadratically with the Mach number $\mathrm{Ma} = U/c_0$ as it tends to zero from above, where $U$ is the speed and $c_0 > 0$ the reference sound speed.

**Theorem.** Let $p = P(\rho)$ be a $C^2$ barotropic equation of state on an open interval $(a,b)$ with $0 \le a < \rho_0 < b$, and let the reference sound speed be $c_0 = \sqrt{P'(\rho_0)} > 0$. Fix $\delta > 0$. Consider a family, indexed by $0 \le \mathrm{Ma} < \delta$, of steady smooth inviscid barotropic streamlines with no body force, connecting a stagnation state $(\rho_0,p_0,\mathbf{u}=\mathbf{0})$ to a moving state $(\rho,p,\mathbf{u})$, where $p_0=P(\rho_0)$, $p=P(\rho)$, $U=|\mathbf{u}|=c_0\mathrm{Ma}$, and velocities lie in a finite-dimensional real inner-product space. More precisely, for each index the density $r_{\mathrm{Ma}}(s)$ and velocity $\mathbf{v}_{\mathrm{Ma}}(s)$ are $C^1$ on $s\in[0,1]$, the density stays in $(a,b)$, the endpoints satisfy $r_{\mathrm{Ma}}(0)=\rho_0$, $\mathbf{v}_{\mathrm{Ma}}(0)=0$, $\rho(\mathrm{Ma})=r_{\mathrm{Ma}}(1)$, and $|\mathbf{v}_{\mathrm{Ma}}(1)|=c_0\mathrm{Ma}$, and the projected steady Euler equation is

$$
\left\langle\mathbf{v}_{\mathrm{Ma}},\mathbf{v}'_{\mathrm{Ma}}\right\rangle
+\frac{P'(r_{\mathrm{Ma}})}{r_{\mathrm{Ma}}}r'_{\mathrm{Ma}}=0
\quad (0<s<1).
$$

Select the reference branch $\rho(\mathrm{Ma})\to\rho_0$ as $\mathrm{Ma}\to0^+$. All asymptotic estimates and limits below use this right-hand limit.

**1. Barotropic Bernoulli identity.** Along the streamline, the specific enthalpy $h(\rho) = \int_{\rho_0}^\rho \frac{P'(r)}{r}\,dr$ satisfies

$$
\frac{1}{2}U^2 + \int_{\rho_0}^{\rho} \frac{P'(r)}{r}\,dr = 0.
$$

**2. Quadratic Mach-number scaling.** As $\mathrm{Ma} \to 0^+$,

$$
\frac{\rho - \rho_0}{\rho_0} = -\frac{1}{2}\mathrm{Ma}^2 + O(\mathrm{Ma}^4), \qquad \frac{p - p_0}{\rho_0 c_0^2} = -\frac{1}{2}\mathrm{Ma}^2 + O(\mathrm{Ma}^4).
$$

Both normalized variations tend to zero.

For a calorically perfect gas with ratio of specific heats $\gamma > 1$, positive reference pressure $p_0$, and isentrope $P(r)=p_0(r/\rho_0)^\gamma$ on $(a,b)$, the exact stagnation-Mach isentropic density identity, for $0\le\mathrm{Ma}<\delta$ and $\mathrm{Ma}^2 < 2/(\gamma - 1)$, is

$$
\frac{\rho}{\rho_0} = \left(1 - \frac{\gamma - 1}{2}\mathrm{Ma}^2\right)^{1/(\gamma - 1)}.
$$

Its expansion as $\mathrm{Ma}\to0^+$ is

$$
\frac{\rho}{\rho_0}
=1-\frac{1}{2}\mathrm{Ma}^2+\frac{2-\gamma}{8}\mathrm{Ma}^4+O(\mathrm{Ma}^6).
$$

In terms of the local Mach number $M=U/c$, with $c=\sqrt{P'(\rho)}$, the density ratio satisfies

$$
\frac{\rho}{\rho_0}
=\left(1+\frac{\gamma-1}{2}M^2\right)^{-1/(\gamma-1)}.
$$

Along the same family, $M\to0$ and this ratio expands as

$$
\frac{\rho}{\rho_0}
=1-\frac{1}{2}M^2+\frac{\gamma}{8}M^4+O(M^6).
$$

Fix $L>0$ and a point $x$ of the velocity space. Let $\rho_{\mathrm{Ma}}$ and $\mathbf{u}_{\mathrm{Ma}}$ be scalar and vector fields on that space such that, for all sufficiently small $\mathrm{Ma}>0$, both are differentiable at $x$, $\rho_{\mathrm{Ma}}(x)=\rho(\mathrm{Ma})$, $|\mathbf{u}_{\mathrm{Ma}}(x)|\le U$, and the steady continuity equation $\nabla\cdot(\rho_{\mathrm{Ma}}\mathbf{u}_{\mathrm{Ma}})(x)=0$ holds. If

$$
\|D\rho_{\mathrm{Ma}}(x)\|=O(\rho_0\mathrm{Ma}^2/L),
$$

then

$$
(\nabla\cdot\mathbf{u}_{\mathrm{Ma}})(x)=O(\mathrm{Ma}^2U/L),
\qquad
\frac{L}{U}(\nabla\cdot\mathbf{u}_{\mathrm{Ma}})(x)\to0.
$$

Here divergence is the trace of the spatial derivative.

## Expansion

Statement prerequisites:

- [Stagnation density](../perfect-gas-ports/stagnation-density-ratio.md)
- [Speed of sound in an ideal gas](../../waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md)

Proof prerequisites:

- [Stagnation density](../perfect-gas-ports/stagnation-density-ratio.md)
- [Speed of sound in an ideal gas](../../waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md)

## Sources

- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Section 3.6, pp. 164–169, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Section 10, pp. 24–26.
