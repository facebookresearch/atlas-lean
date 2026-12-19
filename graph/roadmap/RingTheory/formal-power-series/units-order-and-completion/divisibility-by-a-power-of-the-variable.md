# Divisibility of a series by a power of the variable

Let $R$ be a semiring with identity, not necessarily commutative, and let $x$ commute with the coefficients. For $f=\sum_{j\ge0}a_jx^j\in R[[x]]$ and an integer $n\ge0$, there is a $g\in R[[x]]$ with $f=x^n g$ if and only if $a_m=0$ for every integer $0\le m<n$. At $n=0$ the coefficient condition is empty.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PowerSeries.X_pow_dvd_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L512-L519).
