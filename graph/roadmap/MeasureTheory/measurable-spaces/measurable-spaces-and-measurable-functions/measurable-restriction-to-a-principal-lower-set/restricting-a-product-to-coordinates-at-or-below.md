# Restricting a product to coordinates at or below an index

Let $I$ be a preordered set, let $X_i$ be a measurable space for each $i\in I$, and fix $a\in I$. Restricting a tuple in $\prod_{i\in I}X_i$ to its coordinates with $i\le a$ defines a measurable map to the product over those indices, with the product sigma-algebra on both sides. No finiteness of the lower set is required. It always contains $a$ by reflexivity; when $I$ is empty there is no $a$ to test.

Source: Mathlib, [`Preorder.measurable_restrictLe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/PreorderRestrict.lean#L28 "Preorder.measurable_restrictLe").
