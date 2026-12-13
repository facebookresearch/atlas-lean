# Group velocity and effective mass of the one-dimensional tight-binding band

For the one-dimensional tight-binding band $E(k) = \varepsilon_0 - 2t\cos(ka)$ ($a, t, \hbar > 0$), the group velocity $v_g(k) = \frac{2ta}{\hbar}\sin(ka)$ vanishes at $k = 0, \pm\pi/a$, and the effective mass $m^*(k) = \frac{\hbar^2}{2ta^2\cos(ka)}$ changes from positive near $k = 0$ to negative near $k = \pm\pi/a$.

**Theorem.** Let $a > 0$, $t > 0$, $\hbar > 0$, and $\varepsilon_0 \in \mathbb{R}$, and let $E(k) = \varepsilon_0 - 2t\cos(ka)$ be the dispersion of the one-dimensional nearest-neighbor tight-binding chain on $[-\pi/a, \pi/a]$.

**1. Group velocity.** For every $k \in [-\pi/a, \pi/a]$, the semiclassical group velocity $v_g(k) = \frac{1}{\hbar}\frac{dE}{dk}$ equals

$$
v_g(k) = \frac{2ta}{\hbar}\sin(ka).
$$

It vanishes at the zone center $k = 0$ and at the Brillouin-zone boundaries $k = \pm\pi/a$ (Bragg-reflected standing waves), is strictly positive on $(0, \pi/a)$ and strictly negative on $(-\pi/a, 0)$, and attains its extremal speeds $\pm 2ta/\hbar$ at the inflection points $k = \pm\pi/(2a)$.

**2. Effective mass and sign change.** The inverse effective mass is

$$
\frac{1}{m^*(k)} = \frac{1}{\hbar^2}\frac{d^2 E}{dk^2} = \frac{2ta^2}{\hbar^2}\cos(ka),
$$

so for every $k \in [-\pi/a, \pi/a]$ with $\cos(ka) \ne 0$ (that is, $k \ne \pm\pi/(2a)$), the effective mass is

$$
m^*(k) = \frac{\hbar^2}{2ta^2\cos(ka)}.
$$

Consequently:

- On the lower half-zone $(-\pi/(2a), \pi/(2a))$, $\cos(ka) > 0$ so $m^*(k) > 0$, with quadratic band-bottom expansion $E(k) = \varepsilon_0 - 2t + \frac{\hbar^2 k^2}{2 m^*(0)} + O(k^4)$ and $m^*(0) = \frac{\hbar^2}{2ta^2} > 0$.
- As $k \to \pm\pi/(2a)$, $E''(k) \to 0$ and $|m^*(k)| \to \infty$ (zero acceleration under a weak force).
- On the upper half-zone $[-\pi/a, -\pi/(2a)) \cup (\pi/(2a), \pi/a]$, $\cos(ka) < 0$ so $m^*(k) < 0$ (hole-like response: an applied force increases $\hbar k$ while decreasing $v_g(k)$), with zone-boundary value $m^*(\pm\pi/a) = -\frac{\hbar^2}{2ta^2} < 0$.

## Context

Exhibits how lattice periodicity produces Bragg reflection at the Brillouin-zone boundary and negative effective mass (hole-like inertia) in the upper half of a tight-binding band.

## Depends on

- [Dispersion and bandwidth of the one-dimensional nearest-neighbor tight-binding chain](one-dimensional-tight-binding-band-dispersion.md)
- [Group velocity of a narrow-band wave packet](../../../waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

- [Dispersion and bandwidth of the one-dimensional nearest-neighbor tight-binding chain](one-dimensional-tight-binding-band-dispersion.md)
- [Group velocity of a narrow-band wave packet](../../../waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Expansion

Differentiating $E(k) = \varepsilon_0 - 2t\cos(ka)$ twice with respect to $k$ gives $E'(k) = 2ta\sin(ka)$ and $E''(k) = 2ta^2\cos(ka)$. Since $a, t, \hbar > 0$, the zeros and signs of $v_g(k)$ and $m^*(k)$ follow directly from those of $\sin(ka)$ and $\cos(ka)$ on $[-\pi/a, \pi/a]$; the denominator $\cos(ka)$ vanishes exclusively at $k = \pm\pi/(2a)$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III (Basic Books, 2010), Sections 13-2 and 13-3, [official online edition](https://www.feynmanlectures.caltech.edu/III_13.html).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 12, pp. 214–229.
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 8, pp. 199–205.
