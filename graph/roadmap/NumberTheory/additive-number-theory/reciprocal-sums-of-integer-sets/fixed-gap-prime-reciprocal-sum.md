# Reciprocal sums for prime pairs with a fixed even gap

Fix an integer $h\ge1$, and let
$T_h=\{p>0:p\text{ and }p+2h\text{ are prime}\}$. Then

$$
\sum_{p\in T_h}\frac1p<\infty.
$$

Consequently the pair-indexed series
$\sum_{p\in T_h}(1/p+1/(p+2h))$ also converges. The primes in a pair
need not be consecutive primes. The gap is fixed; the statement does not
assert convergence after taking the union over all gaps. For $h=1$ this
recovers the convergence in [Brun's theorem](../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-twin-prime-reciprocal-series-summab.md).

This is the case $(a,b)=(1,2h)$ of [the reciprocal sums of primes $p$ with $ap+b$ prime](linear-prime-pair-reciprocal-sum.md) (Wagstaff, Theorem 1, with the definitions of $S_{a,b}$ and $S'_{a,b}$ on p. 2); the pair-indexed series is $S'_{1,2h}$ there.

## Remarks

The comparison $1/(p+2h)\le1/p$ then covers the pair-indexed version.

## Depends on

- [Prime number](../../primes-primality/prime-number.md).

## Proof depends on

- [Reciprocal sums of primes $p$ with $ap+b$ prime](linear-prime-pair-reciprocal-sum.md), at $(a,b)=(1,2h)$.

## Sources

- Samuel S. Wagstaff, Jr., *Sum of Reciprocals of Germain Primes*, Journal of
  Integer Sequences 24 (2021), Article 21.9.5, §2, Theorem 1, with
  $(a,b)=(1,2h)$. The theorem covers both $S_{a,b}$ and the pair-indexed
  $S'_{a,b}$: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Wagstaff/wag4.pdf>.
- Noam D. Elkies, *Math 229: Introduction to Analytic Number Theory*, sieve
  notes, Exercise 3 (the fixed-gap counting bound and reciprocal-sum
  consequence): <https://people.math.harvard.edu/~elkies/M229.15/sieve.pdf>.
