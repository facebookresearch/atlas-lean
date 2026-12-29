# Divisor sum at exponent one

For a natural number $n>0$, let $D(n)$ be the set of its positive divisors, and put $D(0)=\varnothing$. The natural-number-valued divisor-power sum $\sigma_1$ with exponent $1$ satisfies, for every natural number $n$,

$$
\sigma_1(n)=\sum_{d\in D(n)}d.
$$

In particular, $\sigma_1(0)=0$ by the empty sum convention.

## Sources

- Mathlib, [`ArithmeticFunction.sigma_one_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean#L171 "ArithmeticFunction.sigma_one_apply").
