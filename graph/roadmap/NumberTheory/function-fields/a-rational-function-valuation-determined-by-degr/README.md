# A rational-function valuation determined by degree

Let $k$ be a field and $v$ a multiplicative valuation on $k(X)$ with values in a linearly ordered commutative group with zero. Assume $v(c)=1$ for each nonzero constant $c\in k$ and $v(X)>1$. For every nonzero $f=P/Q$ with $P,Q\in k[X]$ nonzero,

$$v(f)=v(X)^{\deg P-\deg Q},$$

where the exponent is an integer.

## Idea

When $v(X)>1$, the leading monomial of a polynomial has strictly larger value than the lower monomials. Passing to a quotient subtracts the two leading degrees.

## Statements

- [Computing a valuation that makes the variable large](computing-a-valuation-that-makes-the-variable-la.md) — `RatFunc.valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X`.

## In Mathlib

- [`RatFunc.valuation_isEquiv_infty_or_adic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/RatFunc/Ostrowski.lean#L259 "RatFunc.valuation_isEquiv_infty_or_adic") — classification into the place at infinity or a finite prime.
