# Maschke's theorem

Mathlib's theorem `MonoidAlgebra.Submodule.exists_isCompl`: let $k$ be a field and $G$ a group whose order is nonzero in $k$, so $G$ is finite and the characteristic of $k$ does not divide $|G|$. Then every submodule of a module over the group algebra $k[G]$ has a complementary submodule. In other words, every representation of $G$ over $k$ is semisimple.

## Idea

Given a subrepresentation, take any linear projection onto it and average it over the group, dividing by $|G|$. The average still restricts to the identity on the subrepresentation, and it commutes with the action of $G$; its kernel is the complement. The same averaging gives a left inverse of any injective map, which is the form proved first.

## Statements

- [Every subrepresentation has a complement](complements-of-subrepresentations.md): the main statement, `MonoidAlgebra.Submodule.exists_isCompl`.
- [Injective maps of group-algebra modules split](injective-maps-of-k-g-modules-split.md): the splitting from which the complement is built.

## In Mathlib

- [Simple representations have one-dimensional endomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/FinGroupCharZero.lean#L90 "FDRep.simple_iff_end_is_rank_one")
- [Simple representations are those whose character has norm one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/FinGroupCharZero.lean#L121 "FDRep.simple_iff_char_is_norm_one")
