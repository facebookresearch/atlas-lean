# Differentiation lowers the Bernoulli polynomial index

Write $B_n(X)=\sum_{i=0}^n\binom ni B_i X^{n-i}$ over $\mathbb Q$, where the Bernoulli numbers use $B_1=-1/2$. For every natural $k$,

$$\frac{d}{dX}B_{k+1}(X)=(k+1)B_k(X).$$

## Idea

These polynomials behave under differentiation like monomials: the index becomes the coefficient and then drops by one, although the lower terms need not vanish.

## Statements

- [The first derivative in the Bernoulli polynomial family](the-first-derivative-in-the-bernoulli-polynomial.md) — `Polynomial.derivative_bernoulli_add_one`.

## In Mathlib

- [`Polynomial.bernoulli`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/BernoulliPolynomials.lean#L47 "Polynomial.bernoulli") — the defining sum for the polynomials.
