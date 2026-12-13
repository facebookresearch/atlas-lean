# Reciprocal sum of Sophie Germain primes

Let $\mathcal S=\{p>0:p\text{ and }2p+1\text{ are prime}\}$. Then

$$
\sum_{p\in\mathcal S}\frac1p<\infty.
$$

The sum over safe primes $q=2p+1$, with $p\in\mathcal S$, therefore also
converges. Each prime in either set is counted once; $p=2$ and $q=5$ are
included. This is an unconditional convergence statement, not a claim that
there are infinitely many Sophie Germain primes.

This is the case $(a,b)=(2,1)$ of [the reciprocal sums of primes $p$ with $ap+b$ prime](linear-prime-pair-reciprocal-sum.md) (Wagstaff, Theorem 1, with the definition of $S'_{a,b}$ on p. 2); the safe-prime sum is the part of the series $S'_{2,1}$ there over the primes $2p+1$.

## Remarks

Prove the safe-prime consequence by the injective map $p\mapsto2p+1$ and reciprocal comparison.

## Depends on

- [Sophie Germain primes](../../primes-primality/special-primes/sophie-germain-primes/is-sophie-germain-prime.md).

## Proof depends on

- [Reciprocal sums of primes $p$ with $ap+b$ prime](linear-prime-pair-reciprocal-sum.md), at $(a,b)=(2,1)$.

## Sources

- Samuel S. Wagstaff, Jr., *Sum of Reciprocals of Germain Primes*, Journal of
  Integer Sequences 24 (2021), Article 21.9.5, §2, Theorem 1, with
  $(a,b)=(2,1)$. The safe-prime conclusion follows by reciprocal comparison:
  <https://cs.uwaterloo.ca/journals/JIS/VOL24/Wagstaff/wag4.pdf>.
- Noam D. Elkies, *Math 229: Introduction to Analytic Number Theory*, sieve
  notes, the discussion following Exercise 4: sieve upper bounds for
  simultaneous prime values of distinct linear polynomials:
  <https://people.math.harvard.edu/~elkies/M229.15/sieve.pdf>.
