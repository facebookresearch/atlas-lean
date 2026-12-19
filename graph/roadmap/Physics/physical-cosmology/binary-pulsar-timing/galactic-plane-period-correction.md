# Galactic rotation term for a height-independent rotation curve

Take the Sun in the Galactic plane at radius $R_0>0$ and a binary at distance $d>0$, Galactic longitude $\ell$ measured from the center direction and latitude $-\pi/2<b<\pi/2$. Define

$$
u=\frac{d\cos b}{R_0}-\cos\ell,\qquad R_1=R_0\sqrt{\sin^2\ell+u^2}>0.
$$

Suppose the in-plane acceleration at each position points toward the Galactic axis with magnitude $V_i^2/R_i$ for $i=0,1$, where $V_0>0$ and $V_1\ge0$ are the circular speeds from a rotation curve independent of height. For light speed $c>0$, the in-plane contribution to the fractional period derivative is

$$
A_{\parallel}=-\frac{V_0^2\cos b}{cR_0}\left(\cos\ell+\frac{V_1^2}{V_0^2}\frac{u}{\sin^2\ell+u^2}\right).
$$

The speeds are those of the rotation curve, not measured speeds of the binary and Sun along their own orbits.

## Depends on

- [Line-of-sight contribution from Galactic acceleration](galactic-acceleration-contribution.md)
- [Radial motion of a binary relative to the Solar System](binary-barycenter-line-of-sight.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Sources

- D. Pathak and M. Bagchi, [*Dynamical effects in the observed rate of change of the orbital and the spin periods of radio pulsars: Improvement in the method of estimation and its implications*](https://arxiv.org/pdf/1712.06590v2), Astrophysical Journal 868 (2018), 123; read in arXiv:1712.06590v2, whose numbering and pages are used: §2.1.1, (6)–(10), p. 5.
- T. Damour and J. H. Taylor, [*On the orbital period change of the binary pulsar PSR 1913+16*](https://articles.adsabs.harvard.edu/pdf/1991ApJ...366..501D), Astrophysical Journal 366 (1991), 501–511, §II, (2.5)–(2.8) for the planar approximation, p. 502.
