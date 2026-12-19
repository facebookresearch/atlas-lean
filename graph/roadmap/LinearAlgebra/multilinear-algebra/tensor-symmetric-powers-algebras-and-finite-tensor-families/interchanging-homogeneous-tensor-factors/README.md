# Interchanging homogeneous tensor factors

Let $R$ be a commutative ring and use a commutative semiring of degrees with decidable equality acting on the additive version of the integer units, as in Mathlib's graded sign convention. Swapping homogeneous tensor factors of degrees $i$ and $j$ interchanges the factors and multiplies by the sign $(-1)^{ji}$.

## Idea

For the usual integer parity the sign is negative only if both factors are odd. Ordinary tensor symmetry would miss precisely that case.

## Statements

- [The grading sign in the commutor](the-grading-sign-in-the-commutor.md) (`TensorProduct.gradedComm_of_tmul_of`)
