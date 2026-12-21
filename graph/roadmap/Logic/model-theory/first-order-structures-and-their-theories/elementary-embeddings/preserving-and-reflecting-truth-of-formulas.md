# Preserving and reflecting truth of formulas

For two structures $M,N$ in the same language, an elementary embedding consists of a function $f:M\to N$ such that for every natural $n$, formula with variables indexed by $n$ positions, and tuple in $M$ of that length, the formula holds in $N$ on its image under $f$ if and only if it holds in $M$ on the original tuple.

## Sources

- Mathlib, [`FirstOrder.Language.ElementaryEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/ElementaryMaps.lean#L44 "FirstOrder.Language.ElementaryEmbedding").
