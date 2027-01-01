# Reciprocal sum of Carmichael numbers

Let $\mathcal C$ be the set of composite positive integers $n$ for which
$a^{n-1}\equiv1\pmod n$ for every integer $a$ coprime to $n$. Then

$$
\sum_{n\in\mathcal C}\frac1n
$$

converges, and its sum is less than $28$. Each Carmichael number is counted
once, not once per Fermat-test base.

## Depends on

- [Carmichael numbers](../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number.md).

## Proof depends on

- [Carmichael numbers as Fermat pseudoprimes to every coprime base](../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number-iff-coprime.md).
- [Oddness of Carmichael numbers](../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-odd.md).
- [Reciprocal sum of odd base-2 pseudoprimes](odd-pseudoprime-reciprocal-sum.md), with bound $33$ (for qualitative convergence only).
- [Carmichael numbers up to $10^{21}$](pseudoprime-carmichael-reciprocal-sums-proof/carmichael-reciprocal-sum-small-range.md)
- [Carmichael numbers between $10^{21}$ and $e^{100}$](pseudoprime-carmichael-reciprocal-sums-proof/carmichael-reciprocal-sum-middle-range.md)
- [Carmichael numbers beyond $e^{100}$](pseudoprime-carmichael-reciprocal-sums-proof/carmichael-reciprocal-sum-large-range.md)

The set $\mathcal C$ is the set of Carmichael numbers, by the first linked page. Bayless and Kinlaw add
the three ranges: $0.0047188 + 17.5412697 + 10.326409 < 27.8724 < 28$ (Theorem 13, p. 14). The series
converges since its terms are positive and its partial sums are bounded.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of
  Reciprocals of Pseudoprimes and Carmichael Numbers*, Journal of Integer
  Sequences 20 (2017), abstract and the Carmichael-number bound:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
