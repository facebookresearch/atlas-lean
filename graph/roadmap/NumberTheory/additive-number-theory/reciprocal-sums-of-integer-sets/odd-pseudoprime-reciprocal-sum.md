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

- [Composite numbers](../../primes-primality/composite-numbers/is-composite.md).

## Proof depends on

- [Base-2 pseudoprimes up to $10^{19}$](pseudoprime-carmichael-reciprocal-sums-proof/pseudoprime-reciprocal-sum-small-range.md)
- [Base-2 pseudoprimes between $10^{19}$ and $e^{100}$](pseudoprime-carmichael-reciprocal-sums-proof/pseudoprime-reciprocal-sum-middle-range.md)
- [Base-2 pseudoprimes beyond $e^{100}$](pseudoprime-carmichael-reciprocal-sums-proof/pseudoprime-reciprocal-sum-large-range.md)

Bayless and Kinlaw add the three ranges: $0.0152612 + 20.369621 + 12.5915827 < 32.9765 < 33$ (Theorem 12,
p. 11). The series converges since its terms are positive and its partial sums are bounded.

## Remarks

Reuse Mathlib's `Nat.FermatPsp n 2` predicate and add the base-2 pseudoprime
counting estimate sufficient for partial summation. Separate the qualitative
counting-to-summability lemma from the explicit finite-range and tail
estimates in Bayless–Kinlaw needed for the bound $33$. Link those results
before exposing the final bound as a proof task. Do not infer convergence
merely from density zero or extend this source to an arbitrary base.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of
  Reciprocals of Pseudoprimes and Carmichael Numbers*, Journal of Integer
  Sequences 20 (2017), abstract and the base-two pseudoprime bound:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
