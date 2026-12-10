# The power series inside the Laurent series field

For a field $k$ use the multiplicative $X$-adic valuation $v$ on $k((X))$, with $v(X)<1$. A Laurent series $f$ has $v(f)\le 1$ if and only if $f$ is the image of some $g\in k[[X]]$ under the usual inclusion. Thus this description of the valuation ring includes elements of value exactly one as well as those of smaller value.

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), PDF of 23 September 2026, §1, discussion of the valuation ring on p. 16 and Example 1.25, p. 17, for the valuation attached to the power series ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LaurentSeries.val_le_one_iff_eq_coe](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L628 "LaurentSeries.val_le_one_iff_eq_coe").
