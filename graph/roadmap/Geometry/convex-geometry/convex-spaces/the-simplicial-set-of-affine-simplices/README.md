# The simplicial set of affine simplices

A convex space over a strictly ordered semiring gives a simplicial set: in degree $n$ take the affine maps from the simplex on $n+1$ ordered vertices to the space. An order-preserving map of vertex sets acts by precomposition with its affine extension between the standard simplices.

## Idea

A face is visible in the list of vertex values: omit the vertex at the chosen position and retain the order of the others.

Source: Mathlib, [`Convexity.ConvexSpace.toSSet.δ_affineMapMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/ToSSet.lean#L85 "Convexity.ConvexSpace.toSSet.δ_affineMapMk").

## Statements

- [Affine simplices form a simplicial set](affine-simplices-form-a-simplicial-set.md)
- [A face omits one vertex of an affine simplex](a-face-omits-one-vertex-of-an-affine-simplex.md)
- [An affine map induces a simplicial map](an-affine-map-induces-a-simplicial-map.md)

## Background

- [Cones of affine simplices](../cones-of-affine-simplices/README.md)
- [Affine maps between convex spaces](../affine-maps-between-convex-spaces/README.md)
