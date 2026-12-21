# An equational test for a vanishing tensor sum

Let a family $(m_i)_{i\in I}$ indexed by a finite set $I$ span a module $M$ over a commutative ring and let $v_i$ belong to another module $N$. Then $\sum_i m_i\otimes v_i=0$ exactly when there are a finite auxiliary set $J$, vectors $y_j\in N$ for $j\in J$ and coefficients $a_{ij}$ such that $v_i=\sum_j a_{ij}y_j$ for each $i$ and $\sum_i a_{ij}m_i=0$ for each $j$.

## Idea

Substituting the coefficient expansion moves every scalar to the first tensor factor. Each resulting inner sum is then a relation among the chosen generators.

## Statements

- [Exposing relations in a spanning family](exposing-relations-in-a-spanning-family.md) (`TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero`)
