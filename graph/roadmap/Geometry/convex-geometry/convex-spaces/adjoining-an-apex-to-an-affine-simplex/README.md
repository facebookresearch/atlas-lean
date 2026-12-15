# Adjoining an apex to an affine simplex

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities and $Y$ a convex space over $R$. For $n\ge 0$, let $s$ be an affine map from the standard $R$-simplex on $n$ vertices to $Y$, and let $y\in Y$. Its cone with apex $y$ is the affine map on the simplex with $n+1$ vertices whose value at vertex $0$ is $y$ and whose value at vertex $i+1$ is the old value of $s$ at vertex $i$, for $0\le i<n$.

## Idea

The construction keeps the old simplex as the face opposite the new vertex. The apex is a new first value, rather than a replacement for one of the old ones. When $n=0$ the new simplex has just one vertex, sent to the chosen apex.

## Statements

- [The cone of an affine simplex with a chosen apex (`Convexity.ConvexSpace.AffineMap.cone`)](the-cone-of-an-affine-simplex-with-a-chosen-apex.md)
- [Coning commutes with affine postcomposition (`Convexity.ConvexSpace.AffineMap.cone_comp`)](coning-commutes-with-affine-postcomposition.md)

## Background

- [Affine maps between convex spaces](../affine-maps-between-convex-spaces/README.md)
