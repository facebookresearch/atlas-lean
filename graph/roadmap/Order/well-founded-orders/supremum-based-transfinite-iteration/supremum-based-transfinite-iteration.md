# Supremum-based transfinite iteration

Let $J$ be a linear order with well-founded strict order, let $I$ have an operation assigning a value to each subset, and let $f:I\to I$. At a minimal index the iteration is the identity. At a successor it composes the preceding iterate with $f$ on the left. At a limit it takes the pointwise indexed supremum of the preceding iterates using the supplied operation.

## Sources

- Mathlib, [`supTransfiniteIterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/TransfiniteIteration.lean#L46 "supTransfiniteIterate").
