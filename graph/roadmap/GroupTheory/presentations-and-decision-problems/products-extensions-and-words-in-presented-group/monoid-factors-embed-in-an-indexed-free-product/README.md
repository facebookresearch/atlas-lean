# Monoid factors embed in an indexed free product

Let $(M_i)_{i\in I}$ be any indexed family of monoids and choose $j\in I$. In their free product, words use tagged letters and are subject only to the multiplication and identity relations in each factor. The canonical map from $M_j$ sending an element to the class of its one-letter word is injective. No finiteness or decidability assumption on $I$ or the monoids is needed.

## Idea

To recover an element from the chosen factor, keep its letters and send every letter from another factor to the identity of the chosen one. This gives a left inverse to the factor map.

Source: Mathlib, [Monoid.CoprodI.of_leftInverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L173 "Monoid.CoprodI.of_leftInverse").

## Statements

- [Injectivity of the canonical factor map](factor-injection.md) — `Monoid.CoprodI.of_injective`.
