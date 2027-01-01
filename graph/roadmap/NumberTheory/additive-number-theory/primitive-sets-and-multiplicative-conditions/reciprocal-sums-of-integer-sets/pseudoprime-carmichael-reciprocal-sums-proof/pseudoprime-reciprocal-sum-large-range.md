# Base-2 pseudoprimes beyond $e^{100}$

Let $\mathcal F_2$ be the set of composite positive integers $n$ with $2^{n-1} \equiv 1 \pmod n$. Then

$$
\sum_{\substack{n \in \mathcal F_2 \\ n > e^{100}}} \frac{1}{n} < 12.5915827.
$$

## Depends on

- [Composite numbers](../../../../primes-primality/composite-numbers/is-composite.md)

## Proof depends on

- [An explicit upper bound for the count of smooth numbers](smooth-count-explicit-bound.md)
- [Primes for which $2$ has small order](primes-with-small-order-of-two.md)
- [Dusart's second-order upper bound for $\pi(x)$](../../../../distribution-of-primes/prime-number-theorem/explicit-bounds-for-the-prime-counting-function/dusart-pi-upper-second-order.md)
- [Dusart's lower bound for $\pi(x)$ for $x \ge 599$](../../../../distribution-of-primes/prime-number-theorem/explicit-bounds-for-the-prime-counting-function/dusart-pi-lower.md)

The case split, the partial summations and the integrals are specified under Expansion.

## Expansion

This node is still to be broken down. Bayless and Kinlaw put $y = \exp(\sqrt{\log x})$, let $p$ be the
largest prime factor of $n$ and $t_p$ the order of $2$ modulo $p$, and split the base-2 pseudoprimes
$n > e^{100}$ into three cases: $p \le y$; $p > y$ with $t_p < p^{1/4}$; $p > y$ with $t_p \ge p^{1/4}$.
The first is counted by $\Psi(x, y)$ and the linked smooth-number bound, giving less than $10.326283$
by partial summation; the second by the linked count of primes with small order of $2$, giving less
than $0.0102719$; the third from $n \equiv p \pmod{p\,t_p}$ and the linked bounds for $\pi$, giving less
than $2.2550278$ after integrals with the exponential integral. The three add to less than
$12.5915827$. A good expansion states each case as a page, with its partial summation and numerical
integral.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §3.3, pp. 8–11:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
