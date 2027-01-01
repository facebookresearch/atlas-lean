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

- [Base-2 pseudoprimes up to $10^{19}$](pseudoprime-carmichael-reciprocal-sums-proof/pseudoprime-reciprocal-sum-small-range.md)
- [Base-2 pseudoprimes between $10^{19}$ and $e^{100}$](pseudoprime-carmichael-reciprocal-sums-proof/pseudoprime-reciprocal-sum-middle-range.md)
- [Base-2 pseudoprimes beyond $e^{100}$](pseudoprime-carmichael-reciprocal-sums-proof/pseudoprime-reciprocal-sum-large-range.md)
- [Counting bound for base-2 Fermat pseudoprimes](odd-pseudoprime-counting-bound.md) (for qualitative convergence only).
- [Convergence and reciprocal tail bound under a logarithmic counting bound](reciprocal-tail-from-counting-bound.md) (for qualitative convergence only).
- [Dusart's estimate for partial sums of prime reciprocals](../../../distribution-of-primes/prime-number-theorem/mertens-theorems/dusart-reciprocal-prime-sum.md).

Bayless and Kinlaw add the three ranges: $0.0152612 + 20.369621 + 12.5915827 < 32.9765 < 33$ (Theorem 12,
p. 11). The series converges since its terms are positive and its partial sums are bounded.

## Remarks

Membership in $\mathcal F_2$ is Mathlib's predicate `Nat.FermatPsp n 2`.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of
  Reciprocals of Pseudoprimes and Carmichael Numbers*, Journal of Integer
  Sequences 20 (2017), abstract and the base-two pseudoprime bound:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
