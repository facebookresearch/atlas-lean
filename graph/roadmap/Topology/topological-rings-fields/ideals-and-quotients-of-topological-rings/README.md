# Ideals and quotients of topological rings

Let $I$ be a left ideal of a topological ring $R$. The topological closure of its carrier is again a left ideal: it is closed under addition, contains zero, and is stable under multiplication on the left by any element of $R$. Its underlying set is precisely $\overline I$. No commutativity or Hausdorff assumption is needed.

## Idea

Fixing a multiplier gives a continuous map on the ring. Since it carries the original ideal into itself, it carries its closure into the closure as well.

## Statements

- [Topological closure of a left ideal (`Ideal.closure`)](topological-closure-of-a-left-ideal.md)

## In Mathlib

- [The quotient topology for an ideal quotient of a commutative ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Ring/Ideal.lean#L71 "topologicalRingQuotientTopology")
