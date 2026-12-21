# Doppler shift for an approaching sound source

In a homogeneous, non-dispersive acoustic medium at rest in $\mathbb R^3$, let sound travel at speed $c>0$. A point source emits with phase $\omega_0\tau$ at emission time $\tau$, where $\omega_0>0$ is its constant angular frequency. It moves directly towards a fixed receiver at constant speed $0<V<c$.

Let $I$ be a nonempty open interval of emission times before the source reaches the receiver, with separation $R(\tau)=d-V\tau>0$ on $I$ for a fixed $d>0$. Assume free propagation without reflections, so that emission at $\tau\in I$ has arrival time

$$
T(\tau)=\tau+R(\tau)/c.
$$

Writing $\tau_e$ for the inverse of this arrival-time map on $T(I)$, the receiver measures angular frequency

$$
\frac{d}{dt}\big(\omega_0\tau_e(t)\big)=\frac{\omega_0}{1-V/c}\qquad(t\in T(I)),
$$

using the retarded phase $\omega_0\tau_e(t)$ at reception time $t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. L. Gregory, S. Sinayoko, A. Agarwal and J. Lasenby, [*An acoustic space-time and the Lorentz transformation in aeroacoustics*](https://arxiv.org/pdf/1403.7511v3#page=16), International Journal of Aeroacoustics **14** (2015), 977–1003, DOI `10.1260/1475-472X.14.7-8.977`. In arXiv:1403.7511v3, §3.4, pp. 16–17, (58)–(60) and the ratio immediately after (60), set the receiver Mach vector to zero. The source Mach vector has component $V/c$ along the propagation direction, and their $\omega_S$ is our $\omega_0$.
- W. Moebs, S. J. Ling and J. Sanny, [*University Physics Volume 1*, §17.7](https://openstax.org/apps/archive/20260604.144757/contents/d50f6e32-0fda-46ef-a362-9bd36ca7c97d@d0ed34a:3ef841d0-c558-4a2c-b022-0904659d29a0.xhtml#fs-id1165039449188), OpenStax, 2016, web version `d0ed34a`, (17.18) and the calculation for observer Y immediately before it. Take the approaching sign; the ratio is unchanged in [angular frequencies](angular-frequency.md).
- Lord Rayleigh, [*The Theory of Sound*, vol. II](https://archive.org/details/theoryofsound02raylrich/page/154/mode/2up), 2nd ed., Macmillan, 1896, §298, pp. 154–156, especially p. 156 on emission distance and arrival phase. This supplies the moving-source setting, not the exact frequency ratio used here.
- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://web.archive.org/web/20260919233706/https://sjoerdr.win.tue.nl/papers/boek.pdf#page=273), Eindhoven University of Technology, 6 September 2026, §9.2, (9.16)–(9.19), p. 264, the derivatives above (9.20) and (9.21), p. 265, and the straight trajectory on p. 266. Set the emission angle to zero and substitute $V/c$ for the Mach number. The result concerns the phase in (9.21) only, not an approximation to the pressure waveform.
