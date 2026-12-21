# Matrix rows as linear polynomials

For a matrix $M$ over a commutative semiring with finitely many columns, let $p_i=\sum_j M_{ij}X_j$ be the linear polynomial of row $i$, with one variable $X_j$ for each column $j$. Substituting the entries of a column $c$ for the variables gives $p_i(c)=(Mc)_i$.

## Idea

Each column variable occurs only to the first power with coefficient from that row. Evaluation therefore reproduces the row dot product.

## Statements

- [Evaluation of a row polynomial](evaluation-of-a-row-polynomial.md) (`Matrix.toMvPolynomial_eval_eq_apply`)
