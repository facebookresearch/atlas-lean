# Exactly which variables occur in a Witt polynomial

Let $R$ be a commutative ring with identity and characteristic zero. Fix a nonzero natural number $d$. For each $n\ge 0$, consider the polynomial

$$W_n(X)=\sum_{i=0}^{n} d^i X_i^{\,d^{n-i}}\quad\text{in }R[X_0,X_1,\ldots],$$

with each integer coefficient mapped to $R$. The variables that occur with positive exponent in a monomial with nonzero coefficient are **exactly** $X_0,\ldots,X_n$. This is equality of variable sets, not merely an upper bound. It does not assume that $d$ is prime or invertible in $R$.

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §4.2, equation (4.2.1), p. 6, for the defining polynomial at a prime parameter over the integers. The exact variable-set statement in the generality above is the pinned theorem below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [wittPolynomial_vars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L160 "wittPolynomial_vars").
