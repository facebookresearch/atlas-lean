# An explicit lower bound for φ(r)/r

Let $\varphi$ be [Euler's totient function](euler-totient.md).

1. For every integer $r \ge 16$,

    $$
    \frac{\varphi(r)}r \ge \frac1{10\,\log\log r} .
    $$

2. For every integer $r$ with $3 \le r \le 15$, $\varphi(r)/r \ge \frac13$.

So for every integer $N \ge 3$ the number $\tau(N) = \min\bigl(\frac13, \frac1{10 \log\log N}\bigr)$, computable from $N$, satisfies $\varphi(r)/r \ge \tau(N)$ for all integers $3 \le r < N$. The order $1/\log\log r$ cannot be improved, by the products of the first primes.

## Depends on

- [Euler's totient function](euler-totient.md)

## Proof depends on

- [An explicit two-sided bound for the Mertens product](../../../distribution-of-primes/prime-number-theorem/explicit-mertens-type-prime-sum-estimates/explicit-two-sided-mertens-product-bound.md), for the primes $p\le y$ and, for the last sentence, for the products of the first primes
- [Prime factors above a threshold and their totient factor](prime-factors-above-a-threshold.md), for the primes $p>y$, with $y=(\log r)^2$
- The product formula $\varphi(r)/r=\prod_{p\mid r}(1-1/p)$ over the distinct prime factors, from $\varphi(r)\prod_{p\mid r}p=r\prod_{p\mid r}(p-1)$ (`Nat.totient_mul_prod_primeFactors` in Mathlib) by division by $r$ and by the positive product $\prod_{p\mid r}p$
- The series $-\log(1-x)=\sum_{k\ge1}x^k/k$ for $|x|<1$ (`Real.hasSum_pow_div_log_of_abs_lt_one` in Mathlib), for the numerical bounds for $\log 16$ and $\log\log 16$

## Expansion

First compare with the explicit bound for $r/\varphi(r)$, valid for all $r \ge 3$, in J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, *Illinois Journal of Mathematics* 6 (1962), Theorem 15 (not read; unverified).

The lower bound for the product of $1 - 1/p$ over the primes $p \le y$ and the count of the prime factors of $r$ above $y$ have pages of their own, listed above.

## Related topics

- [Shor success budget after approximation and repetition](../../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-success-budget-after-approximation-and-repetition.md)

## Sources

- Explicit bounds of this kind are known, see the Expansion; the constants given here and the proof are derived here.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Theorem 328 (not read; unverified), for the order $1/\log\log r$.
