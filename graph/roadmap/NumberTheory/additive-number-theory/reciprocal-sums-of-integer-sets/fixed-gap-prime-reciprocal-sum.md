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
recovers the convergence in Brun's theorem.

## Depends on

- [Prime number](../../primes-primality/prime-number.md).

## Proof depends on

- [Selberg's upper bound with the optimal level weights](../../distribution-of-primes/sieve-methods/selberg-sieve/sifted-sum-le-total-mass-div-level-sum-a.md).

The two-linear-form specialization and summation bridge are specified under Expansion.

## Expansion

Specialize the linked Selberg upper bound to the two linear forms $n$ and $n+2h$,
including primes dividing $2h$, to obtain
$\#(T_h\cap[1,x])=O_h(x/(\log x)^2)$. Add the partial-summation or dyadic
summation lemma turning that estimate into summability. The comparison
$1/(p+2h)\le1/p$ then covers the pair-indexed version. Link these
prerequisites before exposing the final theorem as a proof task; neither
the Hardy–Littlewood asymptotic nor infinitude of the pairs is required.

## Sources

- Samuel S. Wagstaff, Jr., *Sum of Reciprocals of Germain Primes*, Journal of
  Integer Sequences 24 (2021), Article 21.9.5, §2, Theorem 1, with
  $(a,b)=(1,2h)$. The theorem covers both $S_{a,b}$ and the pair-indexed
  $S'_{a,b}$: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Wagstaff/wag4.pdf>.
- Noam D. Elkies, *Math 229: Introduction to Analytic Number Theory*, sieve
  notes, Exercise 3 (the fixed-gap counting bound and reciprocal-sum
  consequence): <https://people.math.harvard.edu/~elkies/M229.15/sieve.pdf>.
