# Reciprocal sums of integer sets

Reciprocal sums over sets of positive integers can be finite even when
their members are difficult to count. Examples include
[twin-prime pairs](../../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-twin-prime-reciprocal-series-summab.md),
with the pair-indexed sum $1/p+1/(p+2)$, and
[even base-2 pseudoprimes](../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/even-pseudoprime-reciprocal-sum-bounds.md).
This topic collects such convergence theorems and explicit bounds. Set sums
count each integer once; pair-indexed sums are identified explicitly. None
of the prime-pattern convergence statements assumes that the pattern occurs
infinitely often.
- [Exponent-one part of a positive integer](prime-exponent-one-part.md)
- [A counting bound for integers with many distinct prime divisors](many-distinct-prime-factors-count.md)

## Prime and pseudoprime sets

- [Counting base-2 Fermat pseudoprimes](odd-pseudoprime-counting-bound.md)
- [Reciprocal tails under a logarithmic counting bound](reciprocal-tail-from-counting-bound.md)
- [Odd base-2 Fermat pseudoprimes](odd-pseudoprime-reciprocal-sum.md), with reciprocal sum less than $33$.
- [Carmichael numbers](carmichael-reciprocal-sum.md), with reciprocal sum less than $28$.
- [Proof steps for the reciprocal sums of base-2 pseudoprimes and Carmichael numbers](pseudoprime-carmichael-reciprocal-sums-proof/README.md)
- [Prime pairs with any fixed positive even gap](fixed-gap-prime-reciprocal-sum.md), not necessarily consecutive primes.
- [Sophie Germain primes](sophie-germain-reciprocal-sum.md), and consequently safe primes.
- [Primes $p$ with $ap+b$ prime](linear-prime-pair-reciprocal-sum.md), for coprime $a, b > 0$ with $ab$ even: Wagstaff's general theorem behind the two entries above.
- [Upper bound for linear prime pairs](upper-bound-for-linear-prime-pairs.md)
- [Summation by parts on a half-open interval](summation-by-parts-on-a-half-open-interval.md)

## Divisor conditions and perfect powers

- [Amicable numbers](amicable-reciprocal-sum.md), with reciprocal sum less than $215$.
- [Proof steps for the reciprocal sum of the amicable numbers](amicable-reciprocal-sum-proof/README.md)
- [Primitive nondeficient numbers](primitive-nondeficient-reciprocal-sum.md), including all perfect numbers, even or odd.
- [Powerful numbers](powerful-reciprocal-sum.md), with an exact zeta quotient.
- [Perfect powers](goldbach-euler-sum-over-perfect-powers.md): the Goldbach–Euler identity for shifted reciprocals, and convergence of the unshifted reciprocal sum.
- [The Goldbach–Euler sum over perfect powers: the steps](goldbach-euler-perfect-powers-proof/README.md): the proof by convergent series, through the double series of reciprocal powers.
- [Amicable pairs and their members](amicable-pair-data.md) — the divisor-sum definition and the weight of an unordered pair.
- [Exceptional and residual classes of amicable pairs](amicable-proof-classes.md) — the filters and cutoff conventions for the reciprocal-sum proof.
- [Reciprocal bound for the earlier amicable cases](amicable-prior-cases-bound.md) — bounds the weight outside the residual class by $204.267$.
- [Reciprocal bound for the final amicable congruence class](amicable-final-congruence-class.md) — bounds the residual pair weight by $9.879$ using prime congruences.
- [Unique square–cube factorization of powerful numbers](powerful-square-cube-factorization.md) — a squarefree cube factor makes the representation unique.
- [The squarefree Dirichlet series at 3](squarefree-dirichlet-series-at-three.md) — evaluates the inverse-cube sum over squarefree integers.
- [Reindexing the powerful-number reciprocal series](powerful-reciprocal-sum-reindexing.md) — separates the sum into the square and squarefree cube factors.

## Digit restrictions

- [Integers avoiding a fixed decimal digit block](kempner-omitted-block.md), such as all integers with no digit $9$.
- [Proof steps for the Kempner series of an omitted digit block](kempner-omitted-block-proof/README.md)
- [Palindromic lists and reversal](list-palindrome-reversal.md)
- [Lower power threshold for digit length](digit-length-power-threshold.md)
- [Summability of a nonnegative family by blocks](nonnegative-summability-by-blocks.md)
- [Palindromes and reciprocal sums by digit length](palindrome-reciprocal-blocks.md)
- [Palindromes of one length modulo a divisor of the base](palindrome-count-by-length.md)
- [Bounds for palindrome reciprocal sums at each length](palindrome-reciprocal-block-estimates.md)
- [Geometric majorant for the palindrome tail](palindrome-geometric-tail.md)
- [Convergence of the reciprocal sum of palindromes in a fixed base](convergence-of-palindrome-reciprocals.md)

## Background

[Almost primes of almost-prime index](../../../distribution-of-primes/sieve-methods/almost-primes-of-almost-prime-index/summable-inv-almost-prime-index-set.md)
provide further convergent families: prime-indexed primes $p_{p_n}$,
primes of semiprime index, and semiprimes of prime index. Other examples are
[primitive pseudoperfect numbers](../../../arithmetic-functions/perfect-numbers/pseudoperfect-numbers/conjecture-holds.md)
(Erdős Problem 469) and [Irwin sums for a prescribed digit count](../../../digits-numeration/digit-properties/irwin-series/irwin-sum.md).
An [explicit upper bound for Brun's constant](../../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-constant-upper-bound.md)
quantifies the twin-prime example, with the pair-indexed sum $1/p+1/(p+2)$.

Zero [natural density](../../natural-and-logarithmic-density/has-density.md)
alone does not imply convergence: the
[reciprocal sum of all primes diverges](../../../distribution-of-primes/prime-number-theorem/mertens-theorems/dusart-reciprocal-prime-sum.md).
The unweighted sum $\sum 1/n$ is also different from the weight $1/(n\log n)$
used for [primitive sets](../primitive-sets/conjecture-holds.md).
