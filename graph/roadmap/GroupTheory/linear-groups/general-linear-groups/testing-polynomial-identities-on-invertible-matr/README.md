# Testing polynomial identities on invertible matrices

Let $K$ be an infinite field and $I$ a finite index set with decidable equality, possibly empty. Suppose $p,q$ are polynomials over $K$ in variables $X_{ij}$ indexed by $I\times I$. If substituting $X_{ij}=a_{ij}$ gives the same value for $p$ and $q$ for every invertible $I$-by-$I$ matrix $(a_{ij})$ over $K$, then $p=q$ as polynomials.

## Idea

Invertible matrices provide enough test points here; the set of coefficients is an infinite field.

## Statements

- [Invertible matrices determine a polynomial in the entries](testing-matrix-polynomials.md) — `MvPolynomial.eq_of_eval_eq_on_gl`.
