# Translations, dilations and inversions of the hyperbolic upper half-space

In the upper half-space model of dimension $n\ge 2$, write a point as $x=(u,h)$, with $u\in\mathbb R^{n-1}$ and $h>0$. Each of the following maps is an isometry of the hyperbolic metric:

- A horizontal translation $(u,h)\mapsto(u+b,h)$, for any $b\in\mathbb R^{n-1}$.
- A dilation $x\mapsto\lambda x$ about the origin, for any $\lambda>0$.
- Inversion in any Euclidean sphere perpendicular to the boundary plane: for a sphere of radius $r>0$ with centre $a$ on that plane, the map is $x\mapsto a+r^2(x-a)/\|x-a\|^2$, with the Euclidean norm.

Sources:

- Bruno Martelli, [*An Introduction to Geometric Topology*](https://people.dm.unipi.it/martelli/Geometric_topology.pdf#page=64), version 4 (September 2025), §2.1.10, Proposition 2.1.27, p. 56; §2.1.7, Definition 2.1.19, p. 52, for the inversion formula.
- J. W. Cannon, W. J. Floyd, R. Kenyon and W. R. Parry, “Hyperbolic Geometry”, in *Flavors of Geometry*, MSRI Publications 31 (1997), [§9, proof of Theorem 9.3, observation (1), p. 79](https://library.slmath.org/books/Book31/files/cannon.pdf#page=21), treat boundary-preserving Euclidean isometries of $H$ (including horizontal translations) and positive dilations. In [§13, Fact 6 and its proof, pp. 93–95](https://library.slmath.org/books/Book31/files/cannon.pdf#page=35), they prove that inversion in a sphere centred on the boundary plane is an isometry and give the formula with the centre at the origin.

## Depends on

- [The upper half-space metric](upper-half-space-metric.md)

## Proof depends on

- [The differential of sphere inversion](../../../euclidean-geometry/inversion/inversion-in-spheres-and-moebius-transformations/inversions-and-reflections/conformal-at-inversion.md)
