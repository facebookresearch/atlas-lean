# Shklovskii contribution to the orbital period derivative

Let the Solar System and binary barycenters follow differentiable paths in Euclidean three-space. At a time of positive separation $d$, let $v$ be their relative velocity (binary minus Solar System), $v_T$ its transverse speed and $\mu$ the total proper motion. Let $\hat n$ point from the Solar System to the binary. For light speed $c>0$, the term in the fractional period derivative due to the changing sightline is

$$
S=\frac{v\cdot\dot{\hat n}}{c}=\frac{v_T^2}{cd}=\frac{\mu^2d}{c}.
$$

The rate is positive for nonzero transverse motion and zero when $v_T=0$.

## Depends on

- [Radial motion of a binary relative to the Solar System](binary-barycenter-line-of-sight.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [First-order Doppler factor of an orbital period](first-order-orbital-doppler-factor.md)

## Proof depends on

- [Fréchet derivative of the norm at a nonzero point](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-fderiv-at-norm.md): apply at the nonzero separation vector.
- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): compose the norm with the separation path.
- [Derivative of a pointwise reciprocal](derivative-of-a-pointwise-reciprocal.md): differentiate the reciprocal of the positive distance.
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): multiply that reciprocal by each separation coordinate.

## Sources

- D. Pathak and M. Bagchi, [*Dynamical effects in the observed rate of change of the orbital and the spin periods of radio pulsars: Improvement in the method of estimation and its implications*](https://arxiv.org/pdf/1712.06590v2), Astrophysical Journal 868 (2018), 123; read in arXiv:1712.06590v2, whose numbering and pages are used: §2.2, (18)–(19) and discussion of the sign, pp. 8–9.
- T. Damour and J. H. Taylor, [*On the orbital period change of the binary pulsar PSR 1913+16*](https://articles.adsabs.harvard.edu/pdf/1991ApJ...366..501D), Astrophysical Journal 366 (1991), 501–511, §II, (2.2) and (2.8), p. 502.
