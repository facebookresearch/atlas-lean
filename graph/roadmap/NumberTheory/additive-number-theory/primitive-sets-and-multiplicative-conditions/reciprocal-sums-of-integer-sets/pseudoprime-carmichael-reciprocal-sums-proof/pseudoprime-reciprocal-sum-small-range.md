# Base-2 pseudoprimes up to $10^{19}$

Let $\mathcal F_2$ be the set of composite positive integers $n$ with $2^{n-1} \equiv 1 \pmod n$. Then

$$
\sum_{\substack{n \in \mathcal F_2 \\ n \le 10^{19}}} \frac{1}{n} \le 0.0152612.
$$

## Depends on

- [Composite numbers](../../../../primes-primality/composite-numbers/is-composite.md)

## Proof depends on

The finite computation is specified under Expansion.

## Expansion

This node is still to be broken down. The bound rests on a computation: Feitsma's exhaustive list of
the base-2 pseudoprimes up to $10^{19}$ (Bayless and Kinlaw's reference [12]). Bayless and Kinlaw sum the
reciprocals up to $10^{12}$ exactly ($0.0152608\ldots$) and bound each block $10^k < n \le 10^{k+1}$,
$12 \le k \le 18$, by its count times $10^{-k}$. A good expansion states the enumeration's result in a
form that can be checked, and the summation.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §3.1, p. 7:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
