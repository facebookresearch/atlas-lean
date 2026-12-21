# Embeddings by left multiplication

Let $S$ carry a multiplication with left cancellation: $ax=ay$ implies $x=y$ for all $a,x,y\in S$. For each $a\in S$, left multiplication defines an embedding of the underlying set $S$ into itself, with underlying function $x\mapsto ax$. No identity or associativity is required.

## Idea

The word embedding concerns the underlying sets: the test is whether two inputs can give the same product after the same factor is attached on the left, not whether the translation preserves multiplication.

Source: [Mathlib, `mulLeftEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Embedding.lean#L30 "mulLeftEmbedding").

## Statements

- [Left multiplication as an injective function](left-multiplication-as-an-injective-function.md)
- [The embedding given by a right factor](the-embedding-given-by-a-right-factor.md) — This is the right-handed counterpart: reversing the placement of the fixed factor exchanges the two cancellation hypotheses.
