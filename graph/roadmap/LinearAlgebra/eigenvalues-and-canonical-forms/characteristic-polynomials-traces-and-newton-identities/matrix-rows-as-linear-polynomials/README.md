# Matrix rows as linear polynomials

For a matrix $M$ over a commutative semiring with finitely many columns, evaluate the polynomial for row $i$ by substituting the entries of a column $c$ for its variables. The result equals entry $i$ of $Mc$.

## Idea

Each column variable occurs only to the first power with coefficient from that row. Evaluation therefore reproduces the row dot product.

## Statements

- [Evaluation of a row polynomial](evaluation-of-a-row-polynomial.md) (`Matrix.toMvPolynomial_eval_eq_apply`)
