# Elementary embeddings

For two structures $M,N$ in the same language, an elementary embedding consists of a function $f:M\to N$ such that for every natural $n$, formula with variables indexed by $n$ positions, and tuple in $M$ of that length, the formula holds in $N$ on its image under $f$ if and only if it holds in $M$ on the original tuple.

## Idea

This tests quantified formulas as well as atomic ones. Applied to the inclusion of a substructure, it asks whether quantifiers give the same answers inside and outside it.

## Statements

- [Preserving and reflecting truth of formulas (`FirstOrder.Language.ElementaryEmbedding`)](preserving-and-reflecting-truth-of-formulas.md).

## In Mathlib

- [A substructure whose inclusion preserves and reflects truth of all formulas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/ElementarySubstructures.lean#L48 "FirstOrder.Language.ElementarySubstructure").
