# Topological complements and continuous projections

Let $M$ be a module over a ring, with a topology on its additive group. Two submodules $P,Q$ are topological complements in this order if every $x\in M$ can be written uniquely as $p+q$ with $p\in P$, $q\in Q$, and the projection $x\mapsto p$ onto $P$ along $Q$ is continuous. No continuity of the module operations is part of this definition.

## Idea

The algebraic condition makes the projection well-defined. Its continuity says that extracting the first component respects the topology; the definition does not impose a separate closedness condition on either submodule.

## Statements

- [Complementary submodules with continuous projection (`Submodule.IsTopCompl`)](complementary-submodules-with-continuous-project.md)

## In Mathlib

- [Closed range of a continuous idempotent on a module whose additive group is topological and has closed points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Idempotent.lean#L101 "ContinuousLinearMap.IsIdempotentElem.isClosed_range")
