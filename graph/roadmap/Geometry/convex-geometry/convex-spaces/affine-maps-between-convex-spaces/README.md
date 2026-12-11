# Affine maps between convex spaces

For two convex spaces over the same strictly ordered semiring, an affine map is a function that preserves finite convex combinations: averaging before applying it gives the same point as averaging the images with the original weights.

## Idea

Think of putting labels on the vertices of a simplex. If the labels are points of a convex space, its averaging operation extends the labels across the simplex.

Source: Mathlib, [`Convexity.StdSimplex.affineMapMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMap.lean#L109 "Convexity.StdSimplex.affineMapMk").

## Statements

- [Preservation of finite convex combinations](preservation-of-finite-convex-combinations.md)
- [Vertex values determine an affine map on a standard simplex](vertex-values-determine-an-affine-map-on-a-standard-simplex.md)
- [Affine extension from the vertices](affine-extension-from-the-vertices.md)

## Background

- [Abstract convex spaces](../abstract-convex-spaces/README.md)
