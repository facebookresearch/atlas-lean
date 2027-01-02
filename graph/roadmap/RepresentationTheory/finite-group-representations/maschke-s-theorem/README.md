# Maschke's theorem

Every finite-dimensional complex representation of a finite group is equivalent to the direct sum of a finite family of irreducible subrepresentations; this is the main statement, `MathlibExt.GroupTheory.MaschkeDecomposition.maschke_decomposition`. Mathlib proves the underlying fact over any field in which the order of the group is nonzero, as `MonoidAlgebra.Submodule.exists_isCompl`: every submodule of a module over the group algebra $k[G]$ has a complementary submodule.

## Idea

Given a subrepresentation, take any linear projection onto it and average it over the group, dividing by $|G|$. The average still restricts to the identity on the subrepresentation, and it commutes with the action of $G$; its kernel is a complementary subrepresentation. The page [Maschke's theorem: invariant complements](../../representations-of-groups/semisimple-representations/maschke-invariant-complement.md) states the existence of complements in Mathlib's general form, over any field where the group order is nonzero, `MonoidAlgebra.Submodule.exists_isCompl`. Splitting off complements repeatedly, in finite dimension, ends with a direct sum of irreducible pieces.

## Statements

- [Maschke's theorem](maschke-decomposition.md): the main statement, `MathlibExt.GroupTheory.MaschkeDecomposition.maschke_decomposition`.
- [Over a field with |G| invertible, injective maps of group-algebra modules split for a finite group G](injective-maps-of-k-g-modules-split.md): serves the main statement: the splitting from which the complement is built.

## In Mathlib

- [Over an algebraically closed field in which the group order is nonzero, simple representations are those with one-dimensional endomorphism space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/FinGroupCharZero.lean#L90 "FDRep.simple_iff_end_is_rank_one")
- [Over an algebraically closed field of characteristic zero, simple representations are those whose character has norm one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/FinGroupCharZero.lean#L121 "FDRep.simple_iff_char_is_norm_one")
