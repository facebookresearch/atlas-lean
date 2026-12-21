# Reduced word length in a free group

Let $F(S)$ be the free group on a set $S$ with decidable equality. For $g\in F(S)$, its reduced-word length is the natural number of letters in its reduced representative: a word in generators and their inverses with no adjacent inverse pair. The identity is represented by the empty word, of length zero.

## Idea

To multiply elements, put their reduced words end to end. Letters at the join may cancel, so the resulting reduced word can be shorter than the concatenation.

Sources:

- Main statement: Mathlib, [FreeGroup.norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L442 "FreeGroup.norm").
- Idea: Mathlib, [FreeGroup.norm_mul_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L466 "FreeGroup.norm_mul_le").

## Statements

- [Counting letters in the reduced representative](counting-letters.md) — `FreeGroup.norm`.
- [The length of a product is at most the sum of the lengths](length-of-product.md) — describes how the length behaves under group multiplication.
