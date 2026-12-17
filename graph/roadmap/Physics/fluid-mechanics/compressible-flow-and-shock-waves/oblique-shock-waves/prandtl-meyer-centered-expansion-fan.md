# Prandtl–Meyer centered expansion fan and turning-angle function

In steady two-dimensional supersonic isentropic irrotational flow of a calorically perfect gas ($\gamma > 1$, $M \ge 1$) turning around a convex corner, the flow deflection angle equals the change in the strictly increasing Prandtl–Meyer function $\nu(M)$, bounded above by $\frac{\pi}{2}(\sqrt{(\gamma+1)/(\gamma-1)} - 1)$.

**Theorem.** Let $\gamma > 1$, and consider a steady two-dimensional supersonic ($M > 1$) isentropic irrotational simple-wave expansion of a calorically perfect gas around a convex corner. Across an infinitesimal Mach wave at Mach angle $\mu = \arcsin(1/M)$, flow tangency and momentum balance relate the streamline turning angle $\theta$ and speed $q$ by $d\theta = \sqrt{M^2 - 1}\,\frac{dq}{q}$, and isentropic energy conservation $q^2/2 + a^2/(\gamma - 1) = \mathrm{const}$ gives $\frac{dq}{q} = \frac{dM}{M(1 + \frac{\gamma - 1}{2}M^2)}$.

**1. Prandtl–Meyer differential relation and closed integral.** Integrating from the sonic reference $M = 1$ yields the **Prandtl–Meyer function** $\nu : [1, \infty) \to [0, \nu_{\max})$:

$$
\nu(M) = \int_1^M \frac{\sqrt{s^2 - 1}}{1 + \frac{\gamma - 1}{2}s^2}\,\frac{ds}{s} = \sqrt{\frac{\gamma + 1}{\gamma - 1}}\arctan\!\sqrt{\frac{\gamma - 1}{\gamma + 1}(M^2 - 1)} - \arctan\!\sqrt{M^2 - 1}.
$$

Across a centered expansion fan turning the flow through angle $\Delta\theta > 0$ from upstream Mach number $M_1 \ge 1$ to downstream Mach number $M_2 > M_1$, the Mach numbers are related by $\Delta\theta = \nu(M_2) - \nu(M_1)$.

**2. Monotonicity and maximum turning angle.** On $[1, \infty)$, $\nu$ is strictly increasing with $\nu(1) = 0$ and finite vacuum limit

$$
\nu_{\max} = \lim_{M \to \infty} \nu(M) = \frac{\pi}{2}\left(\sqrt{\frac{\gamma + 1}{\gamma - 1}} - 1\right),
$$

so an attached supersonic expansion from $M_1 \ge 1$ exists if and only if $0 \le \Delta\theta < \nu_{\max} - \nu(M_1)$.

## Context

Isentropic supersonic counterpart to oblique shock waves, explicitly complementing the oblique-shock branch classification for convex corner expansions.

## Depends on

- [Weak and strong branches of the attached oblique shock](weak-and-strong-oblique-shock-branches.md)
- [Speed of sound in an ideal gas](../../../waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md)

## Proof depends on

- [Speed of sound in an ideal gas](../../../waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md)

## Expansion

Differentiating the explicit $\arctan$ formula directly with respect to $M > 1$ (setting $u = \sqrt{M^2 - 1}$, $du/dM = M/u$) gives

$$
\nu'(M) = \frac{M}{u}\left(\frac{1}{1 + \frac{\gamma - 1}{\gamma + 1}u^2} - \frac{1}{1 + u^2}\right) = \frac{\sqrt{M^2 - 1}}{M\big(1 + \frac{\gamma - 1}{2}M^2\big)} > 0.
$$

Evaluating at $M = 1$ gives $\nu(1) = 0$, and taking $M \to \infty$ replaces both $\arctan$ terms by $\pi/2$, giving $\nu_{\max} = \frac{\pi}{2}(\sqrt{(\gamma+1)/(\gamma-1)} - 1)$.

## Sources

- T. Meyer, "Über zweidimensionale Bewegungsvorgänge in einem Gas, das mit Überschallgeschwindigkeit strömt", *Forschungsheft des Vereins Deutscher Ingenieure* 62, 31–67 (1908).
- R. Courant and K. O. Friedrichs, *Supersonic Flow and Shock Waves* (Interscience, 1948; Springer, 1976), Section 109, [doi.org](https://doi.org/10.1007/978-1-4684-9364-1).
- J. D. Anderson, *Modern Compressible Flow*, 3rd ed. (McGraw-Hill, 2003), Section 4.14.
