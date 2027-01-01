# Mfderiv proj

At each point `z` of the total space of a fiber bundle, the tangent map of the projection is
`ContinuousLinearMap.fst 𝕜 EB F`, which forgets the fiber coordinate.

## Remarks

In general, if $f$ is a map between manifolds with corners that has continuous linear derivative $f'$ at a point $x$, then the manifold derivative of $f$ at $x$ equals $f'$.

## Sources

- Mathlib, [`HasMFDerivAt.mfderiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean#L670 "HasMFDerivAt.mfderiv"), for the remark.
