# First-order contact and differentiation along a sheet

For a smooth embedded chart $X$ with $X(q)=p$, the affine plane $p+\operatorname{im}DX(q)$ is the unique plane through $p$ with first-order contact. Any two curves in the sheet with the same velocity there give the same derivative of every smooth surface function. Both tests can be made in the chart, without extending the function off the sheet. Write $A=DX(q)$.

## Expansion

- For a locally regular scalar equation, use the level-set velocity lemmas to identify the tangent directions with the kernel of the defining derivative and hence with the orthogonal complement of the defining gradient. Compute the tangent plane of the unit sphere from both a graph chart and its scalar level equation, checking that both give the plane through the point perpendicular to its radius.
- Among affine planes through $p$, show that $p+\operatorname{im}A$ is the unique one for which $\operatorname{dist}(s,P)=o(\|s-p\|)$ as $s\to p$ along the surface with $s\ne p$.
- Show that orthogonal projection onto a prescribed plane gives smooth local graph coordinates at $p$ exactly when the linear part of the projection restricts to an isomorphism from $\operatorname{im}A$ onto the direction space of that plane. Distinguish local injectivity from existence of a smooth local inverse.
- For a plane through a point of a boundaryless smooth surface, show that if the plane is not tangent then its signed height has nonzero derivative in the chart, so the local zero set contains a smooth arc through the point. Deduce that a locally isolated intersection point forces tangency.
- Show that the scalar derivative functional given by the chart formula is a point derivation and determines the initial velocity: applying it to the restrictions of the three ambient coordinate functions returns the three components of the velocity.
- For a smooth map $H$ between surfaces, identify componentwise differentiation in direction $w$ with the velocity of the image curve. Show that the resulting tangent vector acts on scalar test functions by differentiating their composites with $H$.
- Show that a tangent field is smooth exactly when its two coefficients in each chart frame are smooth. For two smooth tangent fields independent at $p$, use local flows with smooth dependence on initial conditions to construct a transverse coordinate constant along each field. Show that the two coordinates together give a chart in which the fields are nonzero multiples of the two coordinate directions, without assuming that the fields commute.

## Depends on


- [Recognising a sheet in a subset of space](recognising-a-sheet.md)
- [Differential of a smooth map at a point, acting on derivations](../../../differentiable-manifolds/tangent-spaces-and-point-derivations/differential-smooth-map.md)
- [Kernel vectors are velocities of curves in a regular level set](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/level-set-curve-of-tangent-vel.md)
- [Velocities of curves in a level set lie in the kernel of the derivative](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/level-set-tangent-vel-of-curve.md)
- [Smooth regular surface chart](is-surface-chart.md)
- [Affine tangent plane](affine-tangent-plane.md)

## Proof depends on


- [Inverse function theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Affine tangent plane of a smooth graph](tangent-plane-of-a-graph.md)
- [Scalar differentiation along a surface curve in chart coordinates](scalar-derivative-along-a-curve.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§§9A–D, pp. 82–86 and hints to Exercises 9.4–9.7, pp. 194–195](https://arxiv.org/pdf/2012.11814v7#page=82); [Appendix H, Theorem A.29(b), p. 183](https://arxiv.org/pdf/2012.11814v7#page=183) for smooth dependence of local solutions on initial data.
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [§3.1, Proposition 3.1 and the graph example, pp. 65–66](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=65).
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§§1.2.1–2, Theorems 1.23 and 1.32, pp. 12–16](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=20).
