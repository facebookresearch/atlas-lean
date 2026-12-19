# Clairaut’s relation with the parallel line

Let $\gamma$ be a geodesic of positive speed on a smooth surface of revolution, on an interval away from the axis. Let $r(t)$ be the distance from $\gamma(t)$ to the axis, and let $\alpha(t)\in[0,\pi/2]$ be the smaller angle between the velocity and the tangent line to the parallel circle through $\gamma(t)$. Then

$$r(t)\cos\alpha(t)$$

is constant on the interval.

## Depends on

- [Testing acceleration in the tangent plane](../embedded-surface-geodesics/tangent-acceleration.md)
- [The angle from the normalised inner product](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)
- [Reading lengths from a pair of parameters](../smooth-embedded-surface-patches/length-in-parameters.md)

## Proof depends on

- [The signed first integral of the angular equation](signed-angular-momentum-of-a-geodesic.md)
- [The meridian equation at unit speed](unit-speed-meridian-equation.md)
- [Meridians at zero angular momentum](meridians-at-zero-angular-momentum.md)
- [Is First Integral Of Geodesics](../../../differentiable-manifolds/riemannian-geometry/first-integrals-of-the-geodesic-flow/is-first-integral-of-geodesics.md) (the all-time version when the path extends to all real times)

## Expansion

- For the revolution chart $X(u,\phi)=(r(u)\cos\phi,r(u)\sin\phi,h(u))$, relate $J=r^2\dot\phi$ to $\langle\dot\gamma,\partial_\phi X\rangle$. Compare $r\cos\alpha$ with $|J|/v$ at speed $v>0$ and the corresponding signed expression $J/v$ for the unit tangent of increasing longitude.
- Include the zero-momentum meridian. Treat $v=0$ separately, without assigning a velocity angle or dividing by speed. Relate the nonstationary meridian solutions to $s=s_0\pm vt$ in meridian arclength.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §15A, Lemma 15.2 and Exercise 15.3, pp. 123–124, and hint for 15.3, p. 199, for conservation in angular form.
- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), I, authors’ PDF dated 9 October 2025, §16.7, Problem 16.1(iv), p. 476, for the smaller angle convention and the angular equation.
