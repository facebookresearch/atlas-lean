# Induced scalar action on embeddings

Let a group $G$ act on a set $Y$, and let $X$ be any set. There is a scalar operation of $G$ on the set of embeddings (injective functions) $X\hookrightarrow Y$. Given $g\in G$ and an embedding $e$, it returns the embedding $x\mapsto g\cdot e(x)$, the composite of $e$ with the permutation of $Y$ induced by $g$.

## Idea

A translation of the target can change where an embedding lands, but cannot identify two of its images: applying the inverse group element would separate them again.

Source: Mathlib, [`Function.Embedding.smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Embedding.lean#L36 "Function.Embedding.smul").

## Statements

- [Scalar multiplication of an embedding by a group element](compose-with-translation.md)
