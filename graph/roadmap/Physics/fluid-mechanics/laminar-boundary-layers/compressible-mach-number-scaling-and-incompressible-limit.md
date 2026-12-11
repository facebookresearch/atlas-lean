# Mach-number scaling of density fluctuations and the incompressible limit

In steady isentropic barotropic flow with characteristic speed $U$ and ambient sound speed $c_0 > 0$, Bernoulli's relation implies that relative density variations scale quadratically with the Mach number $\mathrm{Ma} = U/c_0$, justifying the incompressible limit as $\mathrm{Ma} \to 0$.

**Theorem.** Let $p = P(\rho)$ be a $C^2$ barotropic equation of state on an open interval $(a,b)$ with $0 \le a < \rho_0 < b$, and let the reference sound speed be $c_0 = \sqrt{P'(\rho_0)} > 0$. Fix $\delta > 0$. Consider a family, indexed by $0 \le \mathrm{Ma} < \delta$, of steady smooth inviscid barotropic streamlines with no body force, connecting a stagnation state $(\rho_0,p_0,\mathbf{u}=\mathbf{0})$ to a moving state $(\rho,p,\mathbf{u})$, where $p_0=P(\rho_0)$, $p=P(\rho)$, $U=|\mathbf{u}|=c_0\mathrm{Ma}$, and velocities lie in a finite-dimensional real inner-product space. More precisely, for each index the density $r_{\mathrm{Ma}}(s)$ and velocity $\mathbf{v}_{\mathrm{Ma}}(s)$ are $C^1$ on $s\in[0,1]$, the density stays in $(a,b)$, the endpoints satisfy $r_{\mathrm{Ma}}(0)=\rho_0$, $\mathbf{v}_{\mathrm{Ma}}(0)=0$, and $\rho(\mathrm{Ma})=r_{\mathrm{Ma}}(1)$, and the projected steady Euler equation is
\[
\left\langle\mathbf{v}_{\mathrm{Ma}},\mathbf{v}'_{\mathrm{Ma}}\right\rangle
+\frac{P'(r_{\mathrm{Ma}})}{r_{\mathrm{Ma}}}r'_{\mathrm{Ma}}=0
\quad (0<s<1).
\]
Select the reference branch $\rho(\mathrm{Ma})\to\rho_0$ as $\mathrm{Ma}\to0^+$. All asymptotic estimates and limits below use this right-hand limit.

**1. Barotropic Bernoulli identity.** Along the streamline, the specific enthalpy $h(\rho) = \int_{\rho_0}^\rho \frac{P'(r)}{r}\,dr$ satisfies

$$
\frac{1}{2}U^2 + \int_{\rho_0}^{\rho} \frac{P'(r)}{r}\,dr = 0.
$$

**2. Quadratic Mach-number scaling.** For small Mach number $\mathrm{Ma} \to 0^+$, expanding $h(\rho)$ around $\rho_0$ yields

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

Equivalently, in terms of the local Mach number $M=U/c$, with $c=\sqrt{P'(\rho)}$, the density ratio satisfies

$$
\frac{\rho}{\rho_0}
=\left(1+\frac{\gamma-1}{2}M^2\right)^{-1/(\gamma-1)}.
$$

Along the same family, $M\to0$ and this ratio expands as

$$
\frac{\rho}{\rho_0}
=1-\frac{1}{2}M^2+\frac{\gamma}{8}M^4+O(M^6).
$$

Consequently, fix $L>0$ and a spatial point $x$. For density and velocity fields that are eventually differentiable at $x$, agree there with the selected density branch, and satisfy $|\mathbf{u}(x)|\le U$, assume the spatial scale bound
\[
\|D\rho(x)\|=O(\rho_0\mathrm{Ma}^2/L).
\]
Then steady continuity $\nabla\cdot(\rho\mathbf{u})=0$ gives
\[
\nabla\cdot\mathbf{u}=O(\mathrm{Ma}^2U/L),
\qquad
\frac{L}{U}\nabla\cdot\mathbf{u}\to0.
\]
Here divergence is the trace of the spatial derivative; the density-amplitude estimate alone does not supply the spatial derivative bound.

In unsteady flow, at any fixed time and spatial point, impose the same spatial hypotheses, differentiability in time, and the temporal scale bound $\partial_t\rho=O(\rho_0\mathrm{Ma}^2\omega)$ for an eventually nonnegative characteristic frequency $\omega$. Interpret the additional acoustic compactness condition $\omega L/c_0\ll1$ as $\omega L/c_0\to0$ along the family. Under unsteady continuity $\partial_t\rho+\nabla\cdot(\rho\mathbf{u})=0$, these conditions give
\[
\nabla\cdot\mathbf{u}=O\!\left(\mathrm{Ma}^2(U/L+\omega)\right),
\qquad
\frac{L}{U}\nabla\cdot\mathbf{u}\to0.
\]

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
