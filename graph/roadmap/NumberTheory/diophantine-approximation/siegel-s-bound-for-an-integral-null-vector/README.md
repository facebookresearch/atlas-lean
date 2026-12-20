# Siegel’s bound for an integral null vector

Let $A$ be an integer matrix with $m$ rows and $n$ columns, where $0<m<n$. There exists a nonzero integer vector $t$ of length $n$ with $At=0$ and

$$\lVert t\rVert_\infty\le\bigl(n\max(1,\lVert A\rVert_\infty)\bigr)^{m/(n-m)},$$

where the matrix norm is the largest absolute value of an entry and the vector norm is the largest absolute coordinate.

## Idea

The map takes more coordinates as inputs than it has as outputs. On a sufficiently large integer box, two inputs therefore produce the same output; the size of the box bounds their difference.

## Statements

- [A small nonzero integer solution of an underdetermined system](a-small-nonzero-integer-solution-of-an-underdete.md) — `Int.Matrix.exists_ne_zero_int_vec_norm_le`.
