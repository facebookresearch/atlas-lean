# A small nonzero integer solution of an underdetermined system

Let $A$ be an integer matrix with $m$ rows and $n$ columns, where $0<m<n$. There exists a nonzero integer vector $t$ of length $n$ with $At=0$ and

$$\lVert t\rVert_\infty\le\bigl(n\max(1,\lVert A\rVert_\infty)\bigr)^{m/(n-m)},$$

where the matrix norm is the largest absolute value of an entry and the vector norm is the largest absolute coordinate.

Source: Mathlib, [SiegelsLemma, line 155](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/SiegelsLemma.lean#L155 "Int.Matrix.exists_ne_zero_int_vec_norm_le").
