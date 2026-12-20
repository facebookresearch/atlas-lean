# Measuring bend by sampling a traversal

A continuous path need not have a tangent, but an ordered sample has edge directions. Sampling more often can reveal a detour hidden by a long chord. The supremum of the resulting turns counts repeated passages separately and is allowed to be infinite.

## Expansion

- For a continuous path $c:[a,b]\to\mathbb R^n$ on a compact interval, define $\Phi$ as the supremum of the turns of its ordered inscribed chains, using the two ends of the interval and omitting zero edges. For a circle domain take cyclically ordered samples and cyclic turns. Give a constant path turn zero; a cyclic sample with just two distinct successive vertices can go out and back.
- On a compact regular $C^2$ arc in $\mathbb R^n$, polygonal turns converge to $\int\kappa\,ds$ as the number of equal arclength cells tends to infinity. For a unit-speed piece with mesh $h$, the normalised secant on a cell differs from the unit tangent at its midpoint by $o(h)$ uniformly (average the first-order Taylor formula for the tangent). Thus the angle between consecutive secants is $h\kappa$ at their common vertex up to $o(h)$, even at curvature zero.
- For a finite concatenation of compact regular $C^2$ pieces (one-sided derivatives up to the ends), the polygonal supremum equals the sum of the smooth integrals and corner angles. Subdivide each piece uniformly in arclength: at a joint the adjacent secants tend to the two one-sided directions. Any given sample can be included by cutting the pieces there first. Refinement then bounds its turn by that limit. The argument works with free ends or with the seam counted as a joint.
- A compact path with finite $\Phi$ has finite length. For an open inscribed chain in a ball of radius $R>0$, sum the dot product of each edge with its own unit direction and collect terms at the vertices. The endpoints contribute at most $2R$ in all (measure positions from the centre); at an interior vertex of turn $\theta$ the contribution is at most $R\,2\sin(\theta/2)\le R\theta$. Thus $L_{\rm chain}\le R(2+\Phi_{\rm chain})$, in particular $L_{\rm chain}\le R(2\pi+\Phi_{\rm chain})$. Taking the supremum of the sampled lengths proves rectifiability.
- The converse fails even for a simple compact plane arc. Complete $e^{-t}(\cos t,\sin t)$, $0\le t<\infty$, by its limit at the origin and parametrise it on a closed interval. Its speed integrates to $\sqrt2$, but successive samples at half-revolutions alternate along a diameter, contributing arbitrarily many reversals.

## Depends on

- [Turning at a joint and refinement of a chain](joints.md)
- [Variation on an ordered set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Length as an integral of speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §§4C,F, Proposition 4.5 and Exercises 4.11–4.12, pp. 42–43, 46; polygonal approximations and spiral example, p. 190. Proposition 4.5 and Exercise 4.11 concern the supremum for a smooth space curve, not convergence on a specified sequence of meshes.
- John M. Sullivan, [*Curves of Finite Total Curvature*, arXiv:math/0606007v2](https://arxiv.org/pdf/math/0606007v2), §3, Proposition 3.1 and the discussion of corners, pp. 8–9. The proposition states convergence of polygonal turn as the parameter mesh tends to zero. Equal arclength meshes are one instance; for finitely many regular pieces the spherical change at a jump is the corner angle, rather than the Euclidean distance between the two directions.
