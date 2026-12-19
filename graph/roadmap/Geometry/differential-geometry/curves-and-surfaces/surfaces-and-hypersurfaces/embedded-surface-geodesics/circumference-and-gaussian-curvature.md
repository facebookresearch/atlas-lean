# Gaussian curvature from the circumference of a small distance circle

Fix a point $p$ of a smooth embedded surface $S\subset\mathbb R^3$ without boundary, with its induced metric. For small $r>0$ let $L(r)$ be the Euclidean arclength of one traversal of the smooth loop

$$
C_r(p)=\{q\in S:d_S(p,q)=r\},
$$

where $d_S$ is the infimum of lengths of paths on the surface, not the ambient chord distance. Length along the loop uses the same speed in the induced metric as in space. Let $K(p)$ be the product of the two principal curvatures at $p$, independent of the choice of local unit normal.

As $r\downarrow0$,

$$
L(r)=2\pi r-\frac{\pi}{3}K(p)r^3+o(r^3).
$$

Equivalently, the remainder divided by $r^3$ tends to zero, so the same statement in limit form is

$$
K(p)=\frac{3}{\pi}\lim_{r\downarrow0}\frac{2\pi r-L(r)}{r^3}.
$$

## Depends on

- [The full distance level and its single traversal](small-distance-circle-parametrisation.md)
- [Lengths in surface coordinates](../smooth-embedded-surface-patches/length-in-parameters.md)
- [The shape operator and Gaussian curvature](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)

## Proof depends on

- [The radial equation and initial values of the angular speed](polar-angular-speed.md)
- [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Length as the integral of speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- Diguet, [*Note de M. Diguet*](https://www.numdam.org/item/JMPA_1848_1_13__83_0.pdf#page=3), *Journal de mathématiques pures et appliquées*, 1st series, 13 (1848), pp. 84–85 (angular length element at the foot of p. 84 and the integrated cubic term at the top of p. 85).

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=161), §18H, display following Theorem 18.16, p. 161. The display gives the circumference expansion; the theorem itself concerns [invariance under isometries](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/theorema-egregium.md).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=354), Exercise E.96, p. 354 (the expansion for Euclidean length, posed as an exercise).
