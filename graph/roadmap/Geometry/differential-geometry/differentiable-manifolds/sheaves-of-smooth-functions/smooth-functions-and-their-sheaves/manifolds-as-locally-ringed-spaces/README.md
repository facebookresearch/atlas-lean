# Manifolds as locally ringed spaces

Let $k$ be a nontrivially normed field and $M$ a topological space in the same universe as $k$, with charts and a model with corners in a normed $k$-vector space. Write $\mathcal O_M(U)$ for the ring of smooth $k$-valued functions on an open set $U\subseteq M$, with pointwise operations and ordinary restriction of functions. The associated locally ringed space has underlying space $M$ and structure sheaf $\mathcal O_M$: at each $x\in M$ its stalk, the ring of germs of these functions at $x$, is a local ring.

## Idea

The structure sheaf records which scalar functions are smooth on each open set. At a point, the test for whether a germ has a multiplicative inverse is simply whether its value is nonzero.

## Statements

- [The locally ringed space of smooth scalar functions](structure-sheaf-and-local-stalks.md)
- [A smooth scalar germ is a unit exactly when its value is nonzero](units-in-a-smooth-stalk.md)
- [A smooth map induces a morphism of locally ringed spaces](morphism-induced-by-a-smooth-map.md)
- [Restriction of the smooth structure sheaf to an open subspace](restriction-to-open-subspaces.md)

## Background

- [Evaluation of smooth germs](../evaluation-of-smooth-germs/README.md)

## In Mathlib

- [Local ring structure on the stalk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean#L121 "smoothSheafCommRing.instLocalRing_stalk").
- [Evaluation commutes with pullback of germs along a smooth map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean#L174 "ChartedSpace.stalkMap_locallyRingedSpaceMap_evalHom").
