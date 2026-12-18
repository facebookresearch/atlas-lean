# Complete types over a theory

For a theory $T$ in a language $L$ and a type $I$ of indices, a complete type consists of a theory in $L$ extended by a constant for each index in $I$. It contains the translated axioms of $T$ and is maximal: it is satisfiable and decides every sentence of the expanded language.

## Idea

The added constants play the role of coordinates of a tuple. A sentence in the expanded language can therefore describe a property of that tuple.

## Statements

- [Maximal theories with named coordinates](maximal-theories-with-named-coordinates.md) (`FirstOrder.Language.Theory.CompleteType`).

## In Mathlib

- [Sets of types containing a specified sentence form a topological basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Topology/Types.lean#L36 "FirstOrder.Language.Theory.CompleteType.isTopologicalBasis_range_typesWith").
