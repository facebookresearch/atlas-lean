# Reciprocal sums of primes $p$ with $ap+b$ prime

Let $a$ and $b$ be positive integers with $\gcd(a,b)=1$ and $2\mid ab$, and let
$S_{a,b}$ be the set of primes $p$ such that $ap+b$ is also prime. Then both series

$$
\sum_{p\in S_{a,b}}\frac1p
\qquad\text{and}\qquad
\sum_{p\in S_{a,b}}\left(\frac1p+\frac1{ap+b}\right)
$$

converge. Each prime $p\in S_{a,b}$ contributes one term to each series. This is an
unconditional convergence statement: it does not assert that $S_{a,b}$ is infinite.

For $(a,b)=(1,2)$ the second series is the series of
[Brun's theorem on twin primes](../../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-twin-prime-reciprocal-series-summab.md),
and its sum is [Brun's constant](../../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-constant.md);
for $(a,b)=(2,1)$ the first series is the
[reciprocal sum of Sophie Germain primes](sophie-germain-reciprocal-sum.md).

## Depends on

- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- [Upper bound for linear prime pairs](upper-bound-for-linear-prime-pairs.md)
- [Summation by parts on a half-open interval](summation-by-parts-on-a-half-open-interval.md)

## Expansion

Uniform boundedness of the partial sums of $\sum_{p\in S_{a,b}}1/p$.

## Sources

- Samuel S. Wagstaff, Jr., *Sum of Reciprocals of Germain Primes*, Journal of
  Integer Sequences 24 (2021), Article 21.9.5,
  <https://cs.uwaterloo.ca/journals/JIS/VOL24/Wagstaff/wag4.pdf>: §2, pp. 2–3, Theorem 1
  and its proof.
