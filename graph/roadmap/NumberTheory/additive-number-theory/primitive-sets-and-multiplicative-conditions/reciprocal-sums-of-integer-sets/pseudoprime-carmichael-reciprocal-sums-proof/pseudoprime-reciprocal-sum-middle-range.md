# Base-2 pseudoprimes between $10^{19}$ and $e^{100}$

Let $\mathcal F_2$ be the set of composite positive integers $n$ with $2^{n-1} \equiv 1 \pmod n$. Then

$$
\sum_{\substack{n \in \mathcal F_2 \\ 10^{19} < n \le e^{100}}} \frac{1}{n} \le 20.369621.
$$

## Depends on

- [Composite numbers](../../../../primes-primality/composite-numbers/is-composite.md)

## Proof depends on

- [Square divisors of base-2 pseudoprimes](pseudoprime-square-divisors-wieferich.md)
- [Reciprocal sum over a residue class modulo $2 \cdot 3^2 \cdots 23^2$](residue-class-reciprocal-sum-to-23.md)
- [Dusart's explicit Mertens second theorem](../../../../distribution-of-primes/prime-number-theorem/mertens-theorems/dusart-reciprocal-prime-sum.md)

The residue-class count and the numerical steps are specified under Expansion.

## Expansion

This node is still to be broken down. By the linked lemma on square divisors, base-2 pseudoprimes are
odd and not divisible by $p^2$ for any prime $p < 1093$, and none is congruent to $0$ or $14$ modulo
$21$; so they lie in one of $D' = 354 \cdot 24 \cdot 120 \cdot 168 \cdot 288 \cdot 360 \cdot 528$
residue classes modulo $d = 2 \prod_{i=2}^{9} p_i^2$. The linked residue-class bound gives less than
$56.25587 D'/d < 21.196317$ for all integers in those classes, and Bayless and Kinlaw remove the primes
in the range, which contribute more than $0.826696$ by Dusart's estimate; the difference is $20.369621$.
A good expansion states the count of classes, the removal of the primes and the two numerical evaluations.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §3.2, p. 8:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
