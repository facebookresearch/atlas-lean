# The value at infinity of an integer power of the variable

Let $F$ be a field and $X$ the variable in $F(X)$. For every integer $m$, positive, negative or zero, one has

$$
w_\infty(X^m)=u^m,
$$

where $u^m$ is the value labelled by $m$ in the multiplicative copy of $\mathbb Z$.

## Depends on

- [The degree valuation at infinity](degree-valuation.md)

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, 2026 edition (PDF of 23 September 2026), Theorem 1.22, p. 15, final paragraph of the proof for the value of the reciprocal variable. The displayed assertion for every integer exponent is the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [RatFunc.inftyValuation.X_zpow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Valuation.lean#L103 "RatFunc.inftyValuation.X_zpow"). The construction uses decidable equality on the rational function field.
