# Testing row stochasticity by row sums

Let $M$ be a square matrix on a finite decidable index type over a partially ordered semiring with order-compatible multiplication and addition. The row-stochastic submonoid consists of the matrices with nonnegative entries that fix the all-ones column $\mathbf 1$, meaning $M\mathbf 1=\mathbf 1$. Membership is equivalent to having nonnegative entries and every row sum equal to one.

## Idea

Multiplication by the all-ones column reads off all the row sums in one operation. Nonnegativity is a separate requirement; preserving that column alone does not prevent cancellation.

## Statements

- [The row conditions for a stochastic matrix](the-row-conditions-for-a-stochastic-matrix.md) (`Matrix.mem_rowStochastic_iff_sum`)
