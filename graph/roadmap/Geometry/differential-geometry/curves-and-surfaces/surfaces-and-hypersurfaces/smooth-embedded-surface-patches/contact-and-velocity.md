# First-order contact and differentiation along a sheet

For a smooth embedded chart $X$ with $X(q)=p$, the affine plane $p+\operatorname{im}DX(q)$ is the unique plane through $p$ with first-order contact. Any two curves in the sheet with the same velocity there give the same derivative of every smooth surface function. Both tests can be made in the chart, without extending the function off the sheet. Write $A=DX(q)$.

## Expansion

- For a graph of $h$ the linearised plane is the graph of $Dh$; in a regular scalar equation it is perpendicular to the defining gradient. In particular the coordinate and level descriptions of the unit sphere both give the plane perpendicular to its radius.
- Among affine planes through $p$, the unique one for which the distance from $s\in S$ to the plane is $o(\|s-p\|)$ as $s\to p$ is $p+\operatorname{im}A$.
- Orthogonal projection onto a prescribed plane gives smooth graph coordinates near $p$ if and only if its restriction to $\operatorname{im}A$ is invertible. Merely being one-to-one on the surface is not the differentiable inverse test.
- If a plane meets a boundaryless smooth surface in a locally isolated point, it is the affine tangent plane there. If the plane through the point is not tangent, signed height relative to it has a nonzero derivative on the chart and its zero set contains an arc.
- Given $w=A(a,b)$, every smooth curve in the sheet with initial velocity $w$ differentiates a smooth scalar $f$ to the same number: $a\,\partial_u(f\circ X)(q)+b\,\partial_v(f\circ X)(q)$. The resulting point derivation determines $w$; the restrictions of the three ambient coordinate functions recover its components.
- For a smooth surface-to-surface map $H$, componentwise differentiation in direction $w$ gives the velocity of the image curve. On scalar test functions this vector acts by differentiating their composites with $H$.
- A tangent field is smooth precisely when its two coefficients in each chart frame are smooth. Two smooth tangent fields independent at $p$ admit local coordinates in which they follow the two coordinate directions up to nonzero scalar factors: use smooth local existence of the flow, including smooth dependence on initial conditions, to carry a transverse coordinate constantly along each field. The fields themselves need not commute.

## Depends on

- [Recognising a sheet in a subset of space](recognising-a-sheet.md)
- [Differential of a smooth map at a point, acting on derivations](../../../differentiable-manifolds/tangent-spaces-and-point-derivations/differential-smooth-map.md)
- [Kernel vectors are velocities of curves in a regular level set](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/level-set-curve-of-tangent-vel.md)
- [Velocities of curves in a level set lie in the kernel of the derivative](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/level-set-tangent-vel-of-curve.md)

## Proof depends on

- [Inverse function theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§§9A–D, pp. 82–86 and hints to Exercises 9.4–9.7, pp. 194–195](https://arxiv.org/pdf/2012.11814v7#page=82); [Appendix H, Theorem A.29(b), p. 183](https://arxiv.org/pdf/2012.11814v7#page=183) for smooth dependence of local solutions on initial data.
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [§3.1, Proposition 3.1 and the graph example, pp. 65–66](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=65).
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§§1.2.1–2, Theorems 1.23 and 1.32, pp. 12–16](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=20).
