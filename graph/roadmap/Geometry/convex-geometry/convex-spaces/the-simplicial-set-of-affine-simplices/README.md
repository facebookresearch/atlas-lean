# The simplicial set of affine simplices

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities and $Y$ a convex space over $R$. In the affine-map presentation, the simplicial set of affine simplices of $Y$ has as its $n$-simplices the affine maps into $Y$ from the standard $R$-simplex on $n+1$ vertices. An order-preserving map between finite vertex orders induces an affine map between their standard simplices, and the corresponding simplicial operator acts by precomposition with that map.

## Idea

Evaluating an affine simplex at its vertices gives an ordered tuple of $n+1$ points of $Y$. Conversely, a tuple extends uniquely to an affine map by taking convex combinations with those vertex values. These identifications respect every simplicial operator: precomposition reindexes the tuple. Thus the affine-map presentation gives canonically the same simplicial set as the [vertex-tuple presentation](../../../../Topology/not-yet-classified/linear-chains/lin-sset.md).

## Statements

- [Affine simplices with operators given by precomposition (`Convexity.ConvexSpace.toSSet`)](affine-simplices-with-operators-given-by-precomp.md)

## In Mathlib

- [The affine extension of given vertex values takes those values at the vertices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMap.lean#L119 "Convexity.StdSimplex.affineMapMk_single")
- [Every affine map from a standard simplex is the extension of its vertex values](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMap.lean#L123 "Convexity.StdSimplex.affineMapMk_surjective")
