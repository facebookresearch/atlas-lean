# Topology of the standard simplex

Let $R$ be a ring with a topology and a partial order such that $0<1$, translation preserves and reflects order, and multiplication on either side by a positive scalar preserves strict inequalities. For a vertex set $M$, let $\Delta_R(M)$ be the finitely supported nonnegative weights on $M$ of sum one. Give each finite source simplex $\Delta_R(I)$, for $I$ finite in the same universe as $M$, the topology induced by its weight coordinates in $R^I$. The topology on $\Delta_R(M)$ is the finest topology making all maps $P_g:\Delta_R(I)\to\Delta_R(M)$ continuous, where $P_g$ sums weights over the fibres of $g:I\to M$.

## Idea

Openness can be tested by pulling a set back to each finite source simplex. This explains why the construction starts with ordinary coordinate spaces yet does not impose a product topology on the weights indexed by an infinite vertex set.

## Statements

- [The final topology induced by finite source simplices (`Convexity.StdSimplex.topologicalSpace`)](the-final-topology-induced-by-finite-source-simp.md)

## In Mathlib

- [If the coefficient ring is a topological ring, then for finitely many vertices this topology agrees with the coordinate topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Topology.lean#L159 "Convexity.StdSimplex.isEmbedding_toFun_comp_weights")
- [For finitely many vertices the simplex is compact when the coefficient ring is a strict ordered topological ring with closed order and compact closed order intervals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/CompactSpaceStdSimplex.lean#L68 "Convexity.StdSimplex.compactSpace")
- [An affine map from the simplex into a compatible topological module over a strict ordered topological ring is continuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/ModuleTopology.lean#L25 "Convexity.StdSimplex.continuous_of_affineMap")
- [Linear interpolation between two points of a real standard simplex gives a continuous path](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/PathConnectedSpaceStdSimplex.lean#L21 "Convexity.StdSimplex.continuous_convexCombPair")
