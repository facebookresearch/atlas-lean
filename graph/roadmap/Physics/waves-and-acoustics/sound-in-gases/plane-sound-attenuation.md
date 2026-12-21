# Spatial attenuation of plane sound by viscosity and heat conduction

An ideal gas occupies the half-space $x>0$. Its undisturbed state has zero velocity, uniform pressure $p_0>0$ and uniform density $\rho_0>0$. The mass-specific heat capacities are $C_p$ at fixed pressure and $C_v$ at fixed volume, with $C_p>C_v>0$. Set $\gamma=C_p/C_v$. Let $c>0$ denote the [adiabatic sound speed](speed-of-sound-in-an-ideal-gas.md) and set $b=c/\sqrt{\gamma}$.

Use Lamb's linear model with constant shear viscosity $\mu>0$, zero bulk viscosity and constant thermal conductivity $k>0$. Omit thermal radiation, body forces and the quadratic heating by friction. Set $\nu=\mu/\rho_0$ and $\chi=k/(\rho_0 C_v)$. Drive the plane $x=0$ harmonically at angular frequency $\omega>0$. For a longitudinal mode with factor $\exp(i\omega t+mx)$, where $t$ is time, $i^2=-1$ and $m\in\mathbb C$, take as starting point Lamb's dispersion equation

$$
\omega^3+\left[c^2\omega+i\omega^2\left(\tfrac43\nu+\chi\right)\right]m^2
+\chi\left(ib^2-\tfrac43\nu\omega\right)m^4=0.
$$

Take the acoustic branch travelling into $x>0$, with lossless exponent $-i\omega/c$. Assume $\nu\omega/c^2\ll1$ and $\chi$ comparable to $\nu$. To first order in these two transport coefficients, Lamb obtains

$$
m\simeq-\frac{i\omega}{c}-\alpha,\qquad
\alpha=\frac{\omega^2}{c^3}\left[\frac{2\nu}{3}+\frac12\left(1-\frac{b^2}{c^2}\right)\chi\right].
$$

Here first order means matching the dispersion equation through degree one when both $\nu$ and $\chi$ are scaled by the same small parameter. The resulting amplitude factor $e^{-\alpha x}$ applies to the acoustic mode, not to the additional thermal mode at the driving plane.

## Depends on

- [Speed of sound in an ideal gas](speed-of-sound-in-an-ideal-gas.md): the lossless reference speed.

## Proof depends on

- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): the real part of $m$ gives spatial decay.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 326, p. 575 (kinematic viscosity), Art. 328 (2)–(3), p. 577 (momentum equations), Art. 358 (1) and the paragraph immediately following, p. 645 (Lamb takes the second viscosity $\mu'$ to be zero), Art. 359 (1)–(2), (5)–(6), p. 647 (plane forcing), and Art. 360 (18)–(22) and footnotes, p. 648, (23)–(34), p. 649, (35), p. 650 (conduction, dispersion and choice of decaying modes). Here $\omega,\chi,\alpha$ denote Lamb's $\sigma,\nu',1/l$; the common scaling specifies the truncation in (32)–(34).
