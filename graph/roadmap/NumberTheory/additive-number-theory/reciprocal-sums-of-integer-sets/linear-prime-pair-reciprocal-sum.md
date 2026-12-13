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

## Remarks

Wagstaff (§2, p. 2) notes that for $(a,b)=(1,2)$ the second series is the twin-prime
series, whose sum is Brun's constant, and that for $(a,b)=(2,1)$ the first series is
the reciprocal sum of the Germain primes. See also on main:
[Brun's theorem on twin primes](../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-twin-prime-reciprocal-series-summab.md)
and [Brun's constant](../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-constant.md).

## Depends on

- [Prime number](../../primes-primality/prime-number.md)

## Proof depends on

- [Selberg's upper bound with the optimal level weights](../../distribution-of-primes/sieve-methods/selberg-sieve/sifted-sum-le-total-mass-div-level-sum-a.md), for the route to the counting bound named under Expansion.

Given the counting bound below, the proof is that of the source: the first series has
positive terms, so it suffices to bound its partial sums. Writing them as a Stieltjes sum
against the counting function $\pi_{a,b}(t)$ of the primes $p\le t$ in $S_{a,b}$ and
summing by parts bounds the partial sum up to $x$ by
$\sum_{2\le t\le x}\pi_{a,b}(t)/(t(t+1))$, which stays bounded because
$\pi_{a,b}(t)=O(t/(\log t)^2)$. The second series is treated in the same way.

## Expansion

The proof uses, as a cited input, the counting bound
$\pi_{a,b}(x)\le c\,x(\log x)^{-2}\bigl(1+O(\log\log x/\log x)\bigr)$ for some constant
$c$, which the source quotes from Halberstam and Richert, *Sieve Methods* (1974),
Theorem 3.12. A good expansion states it as its own step, with a settled source read
first-hand, and proves it from main's Selberg upper bound. The lines below are the
instructions carried over unchanged from the two nodes this page serves.

From [the reciprocal sum of Sophie Germain primes](sophie-germain-reciprocal-sum.md):

Specialize the linked Selberg upper bound to the distinct forms $n$ and $2n+1$,
accounting separately for the prime $2$, to obtain
$\#(\mathcal S\cap[1,x])=O(x/(\log x)^2)$. Link these
prerequisites before exposing the final theorem as a proof task. Do not
substitute the conjectural asymptotic or a density-zero estimate for the
sieve upper bound.

From [the reciprocal sums for prime pairs with a fixed even gap](fixed-gap-prime-reciprocal-sum.md):

Specialize the linked Selberg upper bound to the two linear forms $n$ and $n+2h$,
including primes dividing $2h$, to obtain
$\#(T_h\cap[1,x])=O_h(x/(\log x)^2)$. Link these
prerequisites before exposing the final theorem as a proof task; neither
the Hardy–Littlewood asymptotic nor infinitude of the pairs is required.

## Sources

- Samuel S. Wagstaff, Jr., *Sum of Reciprocals of Germain Primes*, Journal of
  Integer Sequences 24 (2021), Article 21.9.5,
  <https://cs.uwaterloo.ca/journals/JIS/VOL24/Wagstaff/wag4.pdf>: §2, p. 2, the
  definitions of $S_{a,b}$, the partial sums $S_{a,b}(x)$ and $S'_{a,b}(x)$ and their
  limits, and the remarks on $(1,2)$ and $(2,1)$; Theorem 1 and its proof, pp. 2–3: the
  limits exist for $\gcd(a,b)=1$ and $2\mid ab$, by the quoted counting bound
  (Halberstam and Richert, Theorem 3.12, as cited there) and summation by parts.
