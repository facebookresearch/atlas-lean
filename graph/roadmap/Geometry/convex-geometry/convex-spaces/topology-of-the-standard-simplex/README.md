# Topology of the standard simplex

For a strictly ordered ring with a topology and any vertex set, give the standard simplex the final topology for the maps from finite standard simplices induced by functions on vertices. The finite source simplices carry the topology inherited from their weight coordinates.

## Idea

For an infinite vertex set, the starting point is still the ordinary coordinate topology on each finite source simplex. The maps from those finite simplices specify the topology of the whole simplex.

Source: Mathlib, [`Convexity.StdSimplex.topologicalSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Topology.lean#L88 "Convexity.StdSimplex.topologicalSpace").

## Statements

- [The final topology from finite simplices](the-final-topology-from-finite-simplices.md)
- [The finite simplex embeds by its weight coordinates](the-finite-simplex-embeds-by-its-weight-coordinates.md)
- [Compactness of a finite standard simplex](compactness-of-a-finite-standard-simplex.md)
- [Continuity of affine maps from a simplex to a topological module](continuity-of-affine-maps-from-a-simplex-to-a-topological-module.md)

## Background

- [Abstract convex spaces](../abstract-convex-spaces/README.md)

## In Mathlib

- [Boundedness of the weight vectors of a finite real simplex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/CompactSpaceStdSimplex.lean#L30 "Convexity.StdSimplex.isBounded_range_toFun_comp_weights")
- [The continuity criterion for an unbundled affine function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/ModuleTopology.lean#L36 "Convexity.StdSimplex.continuous_of_isAffineMap")
