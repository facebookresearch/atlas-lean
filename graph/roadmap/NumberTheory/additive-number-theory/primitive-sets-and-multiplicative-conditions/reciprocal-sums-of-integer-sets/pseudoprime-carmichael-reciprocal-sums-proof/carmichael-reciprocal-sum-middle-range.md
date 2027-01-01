# Carmichael numbers between $10^{21}$ and $e^{100}$

The sum of $1/n$ over the
[Carmichael numbers](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number.md)
$n$ with $10^{21} < n \le e^{100}$ is less than $17.5412697$.

## Depends on

- [Carmichael numbers](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number.md)

## Proof depends on

- [Carmichael numbers are odd with at least three prime factors](carmichael-odd-three-prime-factors.md)
- [Reciprocal sum over a residue class modulo $2 \cdot 3^2 \cdots 29^2$](residue-class-reciprocal-sum-to-29.md)
- [Dusart's explicit Mertens second theorem](../../../../distribution-of-primes/prime-number-theorem/mertens-theorems/dusart-reciprocal-prime-sum.md)
- [A lower bound for the count of odd products of two primes](odd-semiprime-count-lower-bound.md)

The residue-class count, the partial summation and the numerical steps are specified under Expansion.

## Expansion

This node is still to be broken down. Carmichael numbers are odd and squarefree, so they lie in one of
$E = \prod_{i=2}^{10}(p_i^2 - 1)$ residue classes modulo $d' = 2\prod_{i=2}^{10} p_i^2$, and the linked
residue-class bound gives at most $51.6882395E/d'$ for all integers in those classes. Bayless and Kinlaw
then remove the primes in the range (more than $0.7266133$, by Dusart's estimate) and the odd squarefree
products of two primes (a contribution exceeding $2.8327533$ is needed here as a separate estimate;
prove it for this interval), neither of which is a Carmichael number. A good expansion states the
class count, the two removals and the numerical evaluation.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §4.2, pp. 11–12:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
