# Measuring bend by sampling a traversal

A continuous path need not have a tangent, but an ordered sample has edge directions. Sampling more often can reveal a detour hidden by a long chord. The supremum of the resulting turns counts repeated passages separately and is allowed to be infinite.

## Expansion

- Total bending $\Phi$ of a continuous path in $\mathbb R^n$ as the supremum of inscribed turns: ordered samples including both endpoints on a compact interval, cyclic samples and turns on a circle, zero edges omitted, zero turn for constant paths and the two-vertex out-and-back cycle allowed.
- Convergence of polygonal turns on equal arclength meshes to $\int\kappa\,ds$ for a compact regular $C^2$ arc, including the uniform $o(h)$ error between unit secants and midpoint unit tangents and the turn $h\kappa+o(h)$ at each interior vertex as the mesh size $h$ tends to zero, even where curvature vanishes.
- Equality of $\Phi$ with the sum of curvature integrals and corner angles for finitely many compact regular $C^2$ pieces with one-sided derivatives up to the ends, including convergence of the adjacent secants to the one-sided directions, with free ends or a joint at the seam.
- Rectifiability of compact paths of finite $\Phi$ and the open-chain length bound $L_{\rm chain}\le R(2+\Phi_{\rm chain})\le R(2\pi+\Phi_{\rm chain})$ in a ball of radius $R>0$, with endpoint bound $2R$ and vertex bound $2R\sin(\theta/2)\le R\theta$ at turn $\theta$.
- The simple compact plane arc $e^{-t}(\cos t,\sin t)$ for $t\ge 0$, completed at the origin and parametrised on a closed interval: length $\sqrt 2$ and infinite bending from reversals at successive half-turns.

## Depends on

- [Turning at a joint and refinement of a chain](joints.md)
- [Variation on an ordered set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Length as an integral of speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Norm sub le angle](../../../../euclidean-geometry/solid-and-spherical/spherical-geometry/spherical-metric-and-its-isometries/norm-sub-le-angle.md), for the bound on a jump of unit edge directions by the turn angle.
- [Variation along strictly increasing samples](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/variation-along-strictly-increasing-samples.md), for the length of a path as the supremum of its sampled lengths.

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §§4C,F, Proposition 4.5 and Exercises 4.11–4.12, pp. 42–43, 46; polygonal approximations and spiral example, p. 190. Proposition 4.5 and Exercise 4.11 concern the supremum for a smooth space curve, not convergence on a specified sequence of meshes.
- John M. Sullivan, [*Curves of Finite Total Curvature*, arXiv:math/0606007v2](https://arxiv.org/pdf/math/0606007v2), §3, Proposition 3.1 and the discussion of corners, pp. 8–9. The proposition states convergence of polygonal turn as the parameter mesh tends to zero. Equal arclength meshes are one instance; for finitely many regular pieces the spherical change at a jump is the corner angle, rather than the Euclidean distance between the two directions.
