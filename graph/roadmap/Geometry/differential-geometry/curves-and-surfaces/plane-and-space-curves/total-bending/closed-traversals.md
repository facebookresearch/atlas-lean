# Closing a curve: the least bend and its rigidity

A round circle spends exactly one revolution of unsigned turn in returning to its starting direction. The same lower bound holds for any nonconstant closed traversal in $\mathbb R^3$. The shapes attaining it among smooth regular curves are much more restricted than among polygons: a segment traversed out and back attains the bound but is not a regular smooth circle traversal.

## Expansion

- A nonconstant cyclic traversal has polygonal-supremum turn at least $2\pi$ (Fenchel's inequality). If its image is not collinear, sample a nondegenerate triangle; its three exterior angles sum to $2\pi$. In the collinear case two distinct samples give the two reversals of a closed out-and-back chain. For a finite piecewise regular smooth curve this bounds the arc integrals **plus** all its corners; for a smooth regular circle traversal it bounds the integral alone.
- For a closed smooth regular curve, for each unit vector $e$ at least one forward tangent has $\langle T,e\rangle\le0$. Otherwise the displacement would have positive component along $e$, since it is the integral of $T$ against arclength. This concerns the **tangents**, not the positions of the curve.
- For a closed four-edge chain in space with distinct vertices and no three collinear, its turn is $2\pi$ exactly when it is the boundary of a planar convex quadrilateral in its given order. Splitting the two angles opposite one another along a diagonal bounds the sum of the four interior angles by the angle sums of the two triangles. Equality puts the diagonal inside both angles, giving planarity and convex order.
- A smooth regular traversal of a circle domain in $\mathbb R^3$ has $\Phi=2\pi$ if and only if it goes exactly once, in either direction, around the boundary of a convex body in an affine plane (interior taken in that plane). Equality forces equality for every nondegenerate inscribed quadrilateral; the cyclic order, not merely containment in a plane, matters. Straight portions are allowed. An $m$-fold circuit of a round circle has $2\pi m$ turn for positive integer $m$.
- For a knot an alternating quadrisecant has four distinct collinear points labelled $a,b,c,d$ in order on the line and visited as $a,c,b,d$ around the knot, up to cyclic shift and reversal. The extra order is not part of the definition of a general quadrisecant.
- Any closed traversal admitting such ordered visits has $\Phi\ge4\pi$: on the inscribed cycle $a,c,b,d,a$ the forward direction reverses at each of its four vertices. This conditional estimate neither supplies the line nor excludes equality. The [strict knot bound](../f-ry-milnor-theorem/fary-milnor-total-curvature.md) concerns nontrivial knots, not arbitrary closed traversals with these four visits.

## Depends on

- [Turn as a supremum over ordered samples](polygonal-samples.md)
- [A convex body in its ambient Euclidean plane](../../../../convex-geometry/convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Four collinear visits in the knot setting](../../../../../Topology/knot-theory/quadrisecant-theorem/has-quadrisecant.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §§3E–F, Theorem 3.11 and Corollary 3.18, pp. 31–34; §§4B–D, Theorem 4.1, Exercises 4.4, 4.7 and Proposition 4.8, pp. 41–44; quadrisecant discussion, p. 190. Their spherical proof of the lower bound is an alternative to sampling polygons.
