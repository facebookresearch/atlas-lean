# Integrating the algebra resolvent against a scalar measure

Let $K$ be a normed field with a measurable structure, let $A$ be a normed ring with normed algebra structures over both $K$ and $\mathbb R$, and let $\mu$ be a measure on $K$. Its resolvent transform sends $a\in A$ to the Bochner integral over $x\in K$ of the ring inverse of $x1_A-a$, where $x1_A$ denotes the scalar image of $x$. The ring inverse is zero at a nonunit. Mathlib’s integral is zero if the integrand is not integrable or the target is not complete; for the zero measure the transform is zero.

Source: Mathlib, [`MeasureTheory.resolventTransform`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/ResolventTransform.lean#L108 "MeasureTheory.resolventTransform").
