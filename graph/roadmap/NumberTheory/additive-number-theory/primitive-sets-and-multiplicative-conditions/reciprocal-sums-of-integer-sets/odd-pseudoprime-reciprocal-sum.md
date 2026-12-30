# Reciprocal sum of odd base-2 pseudoprimes

Let $\mathcal F_2$ be the set of composite positive integers $n$ satisfying
$2^{n-1}\equiv1\pmod n$. Then the series

$$
\sum_{n\in\mathcal F_2}\frac1n
$$

converges, and its sum is less than $33$. These integers are necessarily
odd. Primes are excluded: including them would make the sum diverge.
This is the usual Fermat-pseudoprime convention, distinct from the even
pseudoprimes defined by $2^n\equiv2\pmod n$.

## Depends on

- [Composite numbers](../../../primes-primality/composite-numbers/is-composite.md).
- [Even pseudoprimes](../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/is-even-pseudoprime.md).

## Proof depends on

- [Counting bound for base-2 Fermat pseudoprimes](odd-pseudoprime-counting-bound.md).
- [Convergence and reciprocal tail bound under a logarithmic counting bound](reciprocal-tail-from-counting-bound.md).
- [Dusart's estimate for partial sums of prime reciprocals](../../../distribution-of-primes/prime-number-theorem/mertens-theorems/dusart-reciprocal-prime-sum.md).

The explicit tail bounds are specified under Expansion.

## Expansion

For Mathlib's `Nat.FermatPsp n 2` predicate, the explicit finite-range
and tail estimates in Bayless–Kinlaw needed for the bound $33$ are:

- A finite-range bound for the sum of $1/n$ over $n\in\mathcal F_2$ up to a specified cutoff.
- A bound for the remaining tail at that cutoff such that the two bounds sum to less than $33$.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of
  Reciprocals of Pseudoprimes and Carmichael Numbers*, Journal of Integer
  Sequences 20 (2017), abstract and the base-two pseudoprime bound:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
