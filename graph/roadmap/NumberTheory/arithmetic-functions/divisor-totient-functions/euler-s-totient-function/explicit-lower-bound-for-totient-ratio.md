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

- [Two-sided explicit Mertens bound](../../../distribution-of-primes/prime-number-theorem/explicit-mertens-type-prime-sum-estimates/log-log-add-le-sum-inv-primes-le.md)
- [Bernoulli's inequality](../../../../Analysis/inequalities/bernoulli-s-inequality/README.md), for the product of the factors $1 - 1/p$ with $p > y$

## Expansion

First compare with the explicit bound for $r/\varphi(r)$, valid for all $r \ge 3$, in J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, *Illinois Journal of Mathematics* 6 (1962), Theorem 15 (not read; unverified).

A good expansion separates the lower bound for the product of $1 - 1/p$ over the primes $p \le y$, from the explicit Mertens bound, from the count of the prime factors of $r$ above $y$, for $y = (\log r)^2$.

## Related topics

- [Shor success budget after approximation and repetition](../../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-success-budget-after-approximation-and-repetition.md)

## Sources

- Explicit bounds of this kind are known, see the Expansion; the constants given here and the proof are derived here.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Theorem 328 (not read; unverified), for the order $1/\log\log r$.
