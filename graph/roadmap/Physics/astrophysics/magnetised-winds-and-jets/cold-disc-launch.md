# The 30° test for launching a cold disc wind

In the cold launch model, gas slides along a prescribed poloidal magnetic line. Neglect thermal driving and impose rigid corotation at the Keplerian rate of the footpoint $(r_0,0)$ on the disc midplane $z=0$. Take gravitational constant $G>0$, central mass $M>0$ and $r_0>0$. In terms of cylindrical radius $r>0$ and height $z\in\mathbb R$, use

$$
\omega=\sqrt{GM/r_0^3},\qquad
\Phi_{\rm eff}(r,z)=-\frac{GM}{\sqrt{r^2+z^2}}-\frac{\omega^2r^2}{2}.
$$

Let $s\mapsto(r(s),z(s))$ be a regular $C^1$ meridional curve through the footpoint at $s=0$, defined on an open interval about zero. Set $a=r'(0)$, $b=z'(0)$ and $V(s)=\Phi_{\rm eff}(r(s),z(s))$. Model the line as a rigid wire that exerts no tangential force. Working in the frame corotating at $\omega$, define $f_\parallel$ as the tangential force divided by the gas parcel's mass, positive towards increasing $s$:

$$
f_\parallel(s)=-\frac{V'(s)}{\sqrt{r'(s)^2+z'(s)^2}}.
$$

**Theorem (Blandford–Payne criterion).** The footpoint is stationary for $V$, and its second derivative there is

$$
V'(0)=0,\qquad V''(0)=\omega^2(b^2-3a^2).
$$

For $a,b\ge0$ write $(a,b)=q(\sin i,\cos i)$ with $q>0$ and inclination $0\le i\le\pi/2$ measured from the vertical towards increasing radius. For all sufficiently small $s>0$:

- If $i>\pi/6$, then $f_\parallel(s)>0$: the force points away from the footpoint without thermal assistance.
- If $i<\pi/6$, then $f_\parallel(s)<0$.

At equality the quadratic test gives no sign. The criterion concerns only local forces, not escape or spontaneous motion from exact rest at equilibrium.

## Depends on

- [Circular speed in a Kepler orbit](../../classical-mechanics/gravitation-and-orbits/kepler-s-third-law-for-circular-orbits/kepler-circular-speed.md)
- [Centrifugal term in the Bernoulli invariant](wind-bernoulli.md)

## Proof depends on

- [Local sign from a negative derivative](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/eventually-lt-of-has-deriv-at-neg.md)
- [Local sign from a positive derivative](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/eventually-lt-of-has-deriv-at-pos.md)

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §9.9, p. 56, (9.39)–(9.46) and footnote 16; figure 17, p. 57. We use the exact rotation prescription (9.42) of the reduced model, not a rotation rate modified by magnetic forces.
- R. D. Blandford and D. G. Payne, [*Hydromagnetic flows from accretion discs and the production of radio jets*](https://articles.adsabs.harvard.edu/pdf/1982MNRAS.199..883B), Mon. Not. R. Astron. Soc. 199 (1982), §1, p. 885 and figure 1, p. 886. The wire in this model supplies only normal reaction; we measure force along its unit tangent. Their angle from the disc plane is $\pi/2-i$.
- G. R. J. Lesur, [*Magnetohydrodynamics of protoplanetary discs*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/magnetohydrodynamics-of-protoplanetary-discs/0557575DE812AAA9DD8324A5E6F6165A), J. Plasma Phys. 87 (2021), 205870101, §12.2, p. 95, (12.6) and the discussion immediately below. We express the quadratic term as half the second variation in the tangent direction.
