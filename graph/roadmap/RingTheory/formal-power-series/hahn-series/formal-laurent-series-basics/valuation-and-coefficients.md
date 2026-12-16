# Reading a valuation bound from Laurent coefficients

Let $k$ be a field. Write the $X$-adic valuation on $k((X))$ multiplicatively, with $v(X)=u<1$, $u$ a generator of its infinite cyclic group of nonzero values, and $v(0)=0$. For every integer $d$ and Laurent series $f=\sum_i a_iX^i$,

$$
v(f)\le u^d\quad\Longleftrightarrow\quad a_i=0\ \text{for every integer }i<d.
$$

The bound is inclusive: it does not prescribe the coefficient at $d$.

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), PDF of 23 September 2026, discussion of the normalized order on pp. 16–17 and Example 1.25, for the valuation given by a fixed base in the interval from zero to one raised to the order.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §16.8.2, pp. 447–448, for indexing by the lowest exponent.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L571 "LaurentSeries.valuation_le_iff_coeff_lt_eq_zero").
