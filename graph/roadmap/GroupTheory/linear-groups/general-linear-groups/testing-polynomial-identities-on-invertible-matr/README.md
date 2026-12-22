# Testing polynomial identities on invertible matrices

Let $K$ be an infinite field and $I$ a finite index set with decidable equality, possibly empty. Suppose $p,q$ are polynomials over $K$ in variables $X_{ij}$ indexed by $I\times I$. If substituting $X_{ij}=a_{ij}$ gives the same value for $p$ and $q$ for every invertible $I$-by-$I$ matrix $(a_{ij})$ over $K$, then $p=q$ as polynomials.

## Idea

Let $X$ be the matrix of indeterminates. Multiplying $p-q$ by $\det X$ covers the missing test points: the new product vanishes at singular matrices because of the determinant, and at invertible ones because $p$ and $q$ agree there. Over an infinite field this makes the product the zero polynomial. The determinant polynomial is nonzero, so cancellation gives $p=q$.

Source: Mathlib, [the determinant argument](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/MvPolynomial.lean#L35 "MvPolynomial.eq_of_eval_eq_on_gl").

## Statements

- [Invertible matrices determine a polynomial in the entries](testing-matrix-polynomials.md) — `MvPolynomial.eq_of_eval_eq_on_gl`.
