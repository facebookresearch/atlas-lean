# The fraction field of the power series ring over a field

For a field $k$, the coefficient-preserving inclusion $k[[X]]\to k((X))$ makes the Laurent series field a field of fractions of $k[[X]]$. The denominators in this description are all nonzero power series, not just powers of $X$.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §16.8.2, Theorem 16.30 and Exercise 16.24, p. 448.
- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), PDF of 23 September 2026, Example 1.25, p. 17, identifying the fraction field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LaurentSeries.instIsFractionRingPowerSeries](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L317 "LaurentSeries.instIsFractionRingPowerSeries").
