# Topological rings and semirings

A topology on a ring makes it a topological ring when addition and multiplication, as maps on the product, and negation, as a map on the ring, are continuous. The definition also applies when the ring is not assumed to have a unit or associative multiplication; it does not require Hausdorff separation.

## Idea

Continuity here is joint: controlling a product while both factors vary is a stronger test than holding one factor fixed. For a semiring the corresponding definition uses addition and multiplication without a negation operation.

## Statements

- [A topology compatible with the ring operations (`IsTopologicalRing`)](a-topology-compatible-with-the-ring-operations.md)

## In Mathlib

- [Joint continuity of addition and multiplication for a possibly nonunital, nonassociative semiring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Ring/Basic.lean#L51 "IsTopologicalSemiring")
- [Residue rings with the discrete topology, including the modulus-zero convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/ZMod.lean#L26 "ZMod.instDiscreteTopology")
