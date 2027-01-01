# Polynomial equality on a product of infinite sets

Let $R$ be a commutative ring with $1\ne 0$ and no zero divisors. For each index $i$ in a set $I$, let $S_i$ be an infinite subset of $R$. Take two polynomials $p,q\in R[X_i\mid i\in I]$.

Suppose $p(a)=q(a)$ for every assignment $a:I\to R$ with $a(i)\in S_i$ for all $i\in I$. Then $p=q$ as polynomials. The index set may be infinite or empty; in the empty case there is just one assignment.

## Sources

- Mathlib: [MvPolynomial.funext_set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Funext.lean#L56 "MvPolynomial.funext_set").
