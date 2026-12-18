# The Laurent valuation restricts to the rational function valuation

Let $k$ be a field and let $j:k(X)\to k((X))$ be the canonical map at $X=0$. Equip both fields with their multiplicative $X$-adic valuations, using the same generator below one for the value of $X$. For every rational function $q$, its value in $k(X)$ equals the value of $j(q)$ in $k((X))$. The assertion includes $q=0$.

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), PDF of 23 September 2026, Example 1.25, p. 17, for extension of the valuation on the rational function field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LaurentSeries.valuation_coe_ratFunc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L507 "LaurentSeries.valuation_coe_ratFunc").
