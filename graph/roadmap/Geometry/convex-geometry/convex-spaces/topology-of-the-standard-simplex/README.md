# Topology of the standard simplex

Let $R$ be a ring with a topology and a partial order such that $0<1$, translation preserves and reflects order, and multiplication on either side by a positive scalar preserves strict inequalities. For a vertex set $M$, let $\Delta_R(M)$ be the finitely supported nonnegative weights on $M$ of sum one. Give each finite source simplex $\Delta_R(I)$, for $I$ finite in the same universe as $M$, the topology induced by its weight coordinates in $R^I$. The topology on $\Delta_R(M)$ is the finest topology making all maps $P_g:\Delta_R(I)\to\Delta_R(M)$ continuous, where $P_g$ sums weights over the fibres of $g:I\to M$.

## Idea

Openness can be tested by pulling a set back to each finite source simplex. This explains why the construction starts with ordinary coordinate spaces yet does not impose a product topology on the weights indexed by an infinite vertex set.

## Statements

- [The final topology induced by finite source simplices (`Convexity.StdSimplex.topologicalSpace`)](the-final-topology-induced-by-finite-source-simp.md)
- [The finite simplex embeds by its weight coordinates (`Convexity.StdSimplex.isEmbedding_toFun_comp_weights`)](the-finite-simplex-embeds-by-its-weight-coordinates.md)
- [Compactness of a finite standard simplex (`Convexity.StdSimplex.compactSpace`)](compactness-of-a-finite-standard-simplex.md)
- [Continuity of affine maps from a simplex to a topological module (`Convexity.StdSimplex.continuous_of_affineMap`)](continuity-of-affine-maps-from-a-simplex-to-a-topological-module.md)

## Background

- [Abstract convex spaces](../abstract-convex-spaces/README.md)

## In Mathlib

- [Boundedness of the weight vectors of a finite real simplex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/CompactSpaceStdSimplex.lean#L30 "Convexity.StdSimplex.isBounded_range_toFun_comp_weights")
- [The continuity criterion for an unbundled affine function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/ModuleTopology.lean#L36 "Convexity.StdSimplex.continuous_of_isAffineMap")
