# Small types

A type $A$ in universe $v$ is small relative to universe $w$ if there exists a type $S$ in universe $w$ for which the type of equivalences from $A$ to $S$ is nonempty.

## Idea

Smallness asks for a copy in the specified universe, not for the original type itself to belong to it.

## Statements

- [Smallness relative to a universe](smallness-relative-to-a-universe.md) (`Small`).

## In Mathlib

- [Comparing two universes by smallness of every type in the first](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/UnivLE.lean#L49 "UnivLE").
- [The map into the propositional sort lift is bijective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ULift.lean#L50 "PLift.up_bijective").
- [The projection from a universe lift is injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/ULift.lean#L19 "ULift.down_injective").
- [Universe comparison via an embedding between the types of ordinals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/UnivLE.lean#L34 "univLE_iff_exists_embedding").
