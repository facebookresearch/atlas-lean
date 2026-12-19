# Support cardinality of a quotient

Let $k$ be a field and $\Gamma$ a linearly ordered abelian group with translation-invariant order. Write $s(f)$ for the cardinality of the set of exponents with nonzero coefficient in a Hahn series $f$. For any $f,g\in k((\Gamma))$,

$$s(f/g)\le s(f)\,\max\{\aleph_0,s(g)\}.$$

The factor $s(f)$ comes from the numerator; the maximum with the countable cardinal is on the denominator side. Division is multiplication by the inverse with $0^{-1}=0$, so the statement includes $g=0$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.cardSupp_div_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Cardinal.lean#L141 "HahnSeries.cardSupp_div_le").
