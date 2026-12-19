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

- W. Moebs, S. J. Ling and J. Sanny, [*University Physics Volume 1*, §17.7](https://openstax.org/books/university-physics-volume-1/pages/17-7-the-doppler-effect#fs-id1165039449188), OpenStax, 2016, web version `d0ed34a`, (17.18) and the calculation for observer Y immediately before it. Take the approaching sign; the ratio is unchanged in [angular frequencies](angular-frequency.md).
- Lord Rayleigh, [*The Theory of Sound*, vol. II](https://archive.org/details/theoryofsound02raylrich/page/154/mode/2up), 2nd ed., Macmillan, 1896, §298, pp. 154–156, especially p. 156 on emission distance and arrival phase. This supplies the moving-source setting, not the exact frequency ratio used here.
- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://sjoerdr.win.tue.nl/papers/boek.pdf#page=273), Eindhoven University of Technology, 6 September 2026, §9.2, (9.16)–(9.19), p. 264, the derivatives above (9.20) and (9.21), p. 265, and the straight trajectory on p. 266. Set the emission angle to zero and use $V/c$ as the source Mach number. The result concerns the phase in (9.21) only, not an approximation to the pressure waveform.
