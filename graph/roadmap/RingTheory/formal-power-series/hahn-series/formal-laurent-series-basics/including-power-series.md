# Coefficients of a power series in the Laurent series ring

Let $R$ be a unital semiring, not necessarily commutative. If $g=\sum_{j\ge 0}a_j X^j$ is an ordinary power series over $R$, its image in $R((X))$ has coefficient $a_i$ at each integer $i\ge 0$ and coefficient zero at every $i<0$. The ordinary and Laurent series use the same indeterminate.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §16.8.2, p. 448, inclusion of ordinary power series in Laurent series in the commutative-ring setting.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.coeff_coe](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L354 "PowerSeries.coeff_coe").
