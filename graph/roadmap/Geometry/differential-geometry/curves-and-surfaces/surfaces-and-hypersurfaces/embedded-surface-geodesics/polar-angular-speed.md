# The initial values and radial equation for angular speed

Fix a point $p$ of a smooth embedded surface $S\subset\mathbb R^3$ without boundary, with its induced metric. In an orthonormal basis $e_1,e_2$ of $T_pS$, put

$$
X(r,\theta)=\exp_p\bigl(r(\cos\theta\,e_1+\sin\theta\,e_2)\bigr),\qquad
b(r,\theta)=\|\partial_\theta X(r,\theta)\|.
$$

The angle is in radians modulo $2\pi$, and the norm is Euclidean. Let $K$ denote the product of the two principal curvatures for either local choice of unit normal.

For all directions and all sufficiently small $r>0$, the angular speed $b$ is positive and satisfies

$$
\partial_r^2 b(r,\theta)+K(X(r,\theta))b(r,\theta)=0,\qquad
b(0,\theta)=0,\qquad \partial_r^+ b(0,\theta)=1.
$$

The last derivative is from positive radii. The equation concerns the normal neighbourhood of $p$, not continuation of the norm through a later zero.

## Depends on

- [Small distance circles in geodesic polar coordinates](small-distance-circle-parametrisation.md)
- [Principal curvatures and their product](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)

## Proof depends on

- [The differential of the exponential at zero](../../../differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)
- [Radial orthogonality from Gauss's lemma](../../../differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/radial-minimisation/radial-gauss-lemma.md)
- [The signed transverse coefficient of a geodesic family](../curvature-of-hypersurfaces/metric-recovery.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §10C, p. 93 (curvature convention), §18A, Observation 18.1 and Lemma 18.2, pp. 149–150, §18C, Proposition 18.3 and the sign convention on pp. 151–154, and §18F, proof of Proposition 18.10, p. 159 (initial values and radial equation before the curvature sign cases).
