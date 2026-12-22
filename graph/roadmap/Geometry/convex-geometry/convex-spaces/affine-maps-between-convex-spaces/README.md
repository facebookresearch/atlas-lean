# Affine maps between convex spaces

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities, and let $X$ and $Y$ be $R$-convex spaces. An affine map from $X$ to $Y$ consists of a function $f:X\to Y$ preserving finite convex combinations: for every system of nonnegative weights of finite support and total one on $X$, applying $f$ to the corresponding average gives the average of the images with the same weights. If several inputs have the same image, their weights at that image are added.

## Idea

This condition makes sense without origins on either side. In particular an affine map between real vector spaces need not send zero to zero: a translation preserves convex combinations.

## Statements

- [Maps preserving finite convex combinations (`Convexity.ConvexSpace.AffineMap`)](maps-preserving-finite-convex-combinations.md)
