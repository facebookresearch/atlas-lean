# A primitive polynomial of total degree one is irreducible

Let $R$ be a commutative integral domain, $I$ a set, and $p\in R[X_i:i\in I]$ a polynomial of total degree exactly one. Suppose that every $r\in R$ dividing every coefficient of $p$ is a unit of $R$. Then $p$ is irreducible in $R[X_i:i\in I]$.

The test includes the constant coefficient: the polynomial need not be homogeneous.

## Sources

- [*Factorization in Polynomial Rings*](https://www.math.columbia.edu/~khovanov/MA2_2022/files/05_polyfactor.pdf), Columbia course notes, PDF of 13 February 2019, Example 2.10, p. 8, for one indeterminate over a field. The arbitrary integral domain and coefficient hypothesis are those of the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.irreducible_of_totalDegree_eq_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/IrreducibleQuadratic.lean#L133 "MvPolynomial.irreducible_of_totalDegree_eq_one").
