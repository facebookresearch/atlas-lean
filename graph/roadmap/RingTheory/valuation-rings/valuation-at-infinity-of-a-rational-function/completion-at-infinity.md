# Completion of the rational function field at infinity

Let $F$ be a field. Endow $F(X)$ with the uniform structure induced by its degree valuation at infinity. The **completion at infinity** of $F(X)$ means its uniform completion for this choice of valuation.

## Depends on

- [The degree valuation at infinity](degree-valuation.md)

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, 2026 edition (PDF of 23 September 2026), Theorem 2.1, p. 20, for completion with respect to a specified valuation; Theorem 1.22, p. 15, for the choice at infinity. Example 2.2 on p. 20 uses the variable-adic valuation instead.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [RatFunc.CompletionAtInfty](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Valuation.lean#L140 "RatFunc.CompletionAtInfty"). The construction uses decidable equality on the rational function field.
