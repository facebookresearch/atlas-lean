# Topological algebras and their homomorphisms

Let $A$ and $B$ be semirings that are algebras over the same commutative semiring $R$. Give $A$ and $B$ topologies. A continuous $R$-algebra homomorphism from $A$ to $B$ is a continuous map preserving addition, multiplication, zero, one and the images of all scalars. No topology on $R$ or continuity of the algebra operations is needed to define the map.

## Idea

There are two tests: forgetting the topology leaves an algebra map, and forgetting the operations leaves a continuous map. Neither test replaces the other.

## Statements

- [Continuous algebra homomorphisms (`ContinuousAlgHom`)](continuous-algebra-homomorphisms.md)

## In Mathlib

- [Restricting continuous scalar multiplication to an intermediate field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/IntermediateField.lean#L27 "IntermediateField.continuousSMul")
- [Closure of a nonunital subalgebra under separate multiplication continuity and continuous fixed scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/NonUnitalAlgebra.lean#L46 "NonUnitalSubalgebra.topologicalClosure")
- [The product topology on the ring and module coordinates of a trivial square-zero extension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/TrivSqZeroExt.lean#L44 "TrivSqZeroExt.instTopologicalSpace")
