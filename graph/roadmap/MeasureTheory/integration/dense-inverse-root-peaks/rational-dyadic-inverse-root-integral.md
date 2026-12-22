# Dyadic peaks at the rationals have integral four but no local upper bound

Enumerate the rationals by $q_0,q_1,\ldots$ and let $g$ be the unit cutoff inverse-square-root
peak. Let $f(x)$ be the sum of the series $\sum_{n\ge0}2^{-n-1}g(x-q_n)$ where this series is
summable, and $f(x)=0$ where it is not (by `Summable.hasSum` and
`tsum_eq_zero_of_not_summable`). Then $f$ is integrable with integral four and takes
arbitrarily large values in every nonempty open interval.

## Sources

- proved here. See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0, §9.2, Exercise 9.3(2), p. 80.
