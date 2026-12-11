# Nonzero constants have value one at infinity

Let $F$ be a field, $X$ an indeterminate, and $a\in F$ nonzero. For the constant rational function with value $a$, the multiplicative valuation at infinity satisfies $w_\infty(a)=1$.

## Depends on

- [The degree valuation at infinity](degree-valuation.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, 2026 edition (PDF of 23 September 2026), Theorem 1.22, p. 15, for the restriction to the constant field in the real-valued normalization.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [RatFunc.inftyValuation.C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Valuation.lean#L94 "RatFunc.inftyValuation.C"). The construction uses decidable equality on the rational function field.
