# Topological lattices

A lattice $L$ with a topology is a topological lattice when both $(x,y)\mapsto x\wedge y$ and $(x,y)\mapsto x\vee y$ are continuous from $L\times L$ with its product topology to $L$.

## Idea

On the real line the two operations are minimum and maximum. Joint continuity means that choosing the larger or smaller value does not cause a discontinuity where the two inputs cross.

## Statements

- [Lattices with continuous meet and join (`TopologicalLattice`)](lattices-with-continuous-meet-and-join.md)

## In Mathlib

- [Taking successive finite joins of continuous functions gives continuous partial suprema](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/PartialSups.lean#L74 "Continuous.partialSups")
