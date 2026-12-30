# An explicit two-sided bound for the Mertens product

For every real $y\ge2$, the product over the primes $p\le y$ satisfies

$$
\frac1{4\log y}<\prod_{p\le y}\Bigl(1-\frac1p\Bigr)<\frac{0.78}{\log y}.
$$

The constants are not optimal: by [Mertens' third theorem](../explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md) the product is asymptotic to $e^{-\gamma}/\log y$, where $\gamma$ is the Euler–Mascheroni constant.

## Depends on

- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- [Two-sided explicit Mertens bound](log-log-add-le-sum-inv-primes-le.md)
- The series $-\log(1-x)=\sum_{k\ge1}x^k/k$ for $|x|<1$ (`Real.hasSum_pow_div_log_of_abs_lt_one` in Mathlib), for the factors $1-1/p$ and for the numerical constants

## Related results

- [Explicit Mertens third theorem](../explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md), for the asymptotic remark

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
