# Continuity of the star operation

For a topological space $A$ equipped with a unary operation $a\mapsto a^{\ast}$, the continuous-star condition means that this map $A\to A$ is continuous. The continuity condition itself imposes no algebraic identities on the operation.

## Idea

For complex conjugation, taking the conjugates of nearby points leaves them nearby. This is the topological ingredient that allows a star operation to respect closure, separately from its algebraic rules.

## Statements

- [A continuous star operation (`ContinuousStar`)](a-continuous-star-operation.md)

## In Mathlib

- [Closing a nonunital star subalgebra without losing stability under star](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/NonUnitalStarAlgebra.lean#L48 "NonUnitalStarSubalgebra.topologicalClosure")
- [The analogous closure construction for a unital star subalgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/StarSubalgebra.lean#L64 "StarSubalgebra.topologicalClosure")
