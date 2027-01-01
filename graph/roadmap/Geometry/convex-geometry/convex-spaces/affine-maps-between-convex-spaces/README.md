# Affine maps between convex spaces

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities, and let $X$ and $Y$ be $R$-convex spaces. An affine map from $X$ to $Y$ consists of a function $f:X\to Y$ preserving finite convex combinations: for every system of nonnegative weights of finite support and total one on $X$, applying $f$ to the corresponding average gives the average of the images with the same weights. If several inputs have the same image, their weights at that image are added.

## Idea

This condition makes sense without origins on either side. In particular an affine map between real vector spaces need not send zero to zero: a translation preserves convex combinations.

Think of putting labels on the vertices of a simplex. If the labels are points of a convex space, its averaging operation extends the labels across the simplex.

Source: Mathlib, [`Convexity.StdSimplex.affineMapMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMap.lean#L109 "Convexity.StdSimplex.affineMapMk").

## Statements

- [Maps preserving finite convex combinations (`Convexity.ConvexSpace.AffineMap`)](maps-preserving-finite-convex-combinations.md)
- [Vertex values determine an affine map on a standard simplex (`Convexity.StdSimplex.affineMap_ext`)](vertex-values-determine-an-affine-map-on-a-standard-simplex.md)
- [Affine extension from the vertices (`Convexity.StdSimplex.affineMapMk`)](affine-extension-from-the-vertices.md)

## Background

- [Abstract convex spaces](../abstract-convex-spaces/README.md)
