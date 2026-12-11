# The value at infinity of a nonzero polynomial

For a field $F$, let $p\in F[X]$ be nonzero. Embed $p$ in $F(X)$ by sending it to $p/1$. Its multiplicative value at infinity is $u^{\deg p}$, where $u^m$ denotes the value indexed by the integer $m$ and $u>1$.

## Depends on

- [The degree valuation at infinity](degree-valuation.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, 2026 edition (PDF of 23 September 2026), Theorem 1.22, p. 15, which specifies the degree character by its restriction to nonzero polynomials. The source uses positive real values there.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [RatFunc.inftyValuation.polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Valuation.lean#L110 "RatFunc.inftyValuation.polynomial"). The construction uses decidable equality on the rational function field.
