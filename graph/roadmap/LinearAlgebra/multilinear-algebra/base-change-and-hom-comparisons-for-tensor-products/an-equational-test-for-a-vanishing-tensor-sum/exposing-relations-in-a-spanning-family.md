# Exposing relations in a spanning family

Let a family $(m_i)_{i\in I}$ indexed by a finite set $I$ span a module $M$ over a commutative ring and let $v_i$ belong to another module $N$. Then $\sum_i m_i\otimes v_i=0$ exactly when there are a finite auxiliary set $J$, vectors $y_j\in N$ for $j\in J$ and coefficients $a_{ij}$ such that $v_i=\sum_j a_{ij}y_j$ for each $i$ and $\sum_i a_{ij}m_i=0$ for each $j$.

Source: Mathlib, [`TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Vanishing.lean#L180 "TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero").
