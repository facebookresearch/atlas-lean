# Carmichael numbers beyond $e^{100}$

The sum of $1/n$ over the
[Carmichael numbers](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number.md)
$n > e^{100}$ is less than $10.326409$.

## Depends on

- [Carmichael numbers](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number.md)

## Proof depends on

- [An explicit upper bound for the count of smooth numbers](smooth-count-explicit-bound.md)
- [Korselt's criterion](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number-iff-korselt.md)
- [Dusart's second-order upper bound for $\pi(x)$](../../../../distribution-of-primes/prime-number-theorem/explicit-bounds-for-the-prime-counting-function/dusart-pi-upper-second-order.md)
- [Dusart's lower bound for $\pi(x)$ for $x \ge 599$](../../../../distribution-of-primes/prime-number-theorem/explicit-bounds-for-the-prime-counting-function/dusart-pi-lower.md)

The case split, the partial summations and the integrals are specified under Expansion.

## Expansion

This node is still to be broken down. Bayless and Kinlaw put $y = \exp(\sqrt{\log x})$ and split the
Carmichael numbers $n > e^{100}$ by their largest prime factor $p$: $p \le y$ or $p > y$. The first case
is counted by $\Psi(x, y)$ and the linked smooth-number bound, giving less than $10.326283$ by partial
summation, as for the base-2 pseudoprimes. In the second, Korselt's criterion gives
$n \equiv p \pmod{p(p - 1)}$, so at most $x/(p(p-1))$ Carmichael numbers up to $x$ have $p$ as a factor;
partial summation with the linked bounds for $\pi$ gives less than $0.000126$. A good expansion states
each case as a page, with its partial summation and numerical integral.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §4.3, pp. 12–14:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
