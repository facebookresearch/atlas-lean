# Evaluation of a row polynomial

For a matrix $M$ over a commutative semiring with finitely many columns, let $p_i=\sum_j M_{ij}X_j$ be the linear polynomial of row $i$, with one variable $X_j$ for each column $j$. Substituting the entries of a column $c$ for the variables gives $p_i(c)=(Mc)_i$.

Source: Mathlib, [`Matrix.toMvPolynomial_eval_eq_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LinearMap/Polynomial.lean#L84 "Matrix.toMvPolynomial_eval_eq_apply").
