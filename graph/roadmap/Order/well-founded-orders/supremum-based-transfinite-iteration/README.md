# Supremum-based transfinite iteration

Let $J$ be a linear order with well-founded strict order, let $I$ have an operation assigning a value to each subset, and let $f:I\to I$. At a minimal index the iteration is the identity. At a successor it composes the preceding iterate with $f$ on the left. At a limit it takes the pointwise indexed supremum of the preceding iterates using the supplied operation.

## Idea

The recursion can be defined before proving any order laws for the supremum operation or monotonicity of $f$; those are additional hypotheses for results about how the iterates compare.

## Statements

- [Supremum-based transfinite iteration (`supTransfiniteIterate`)](supremum-based-transfinite-iteration.md).
