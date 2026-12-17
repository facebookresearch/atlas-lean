# Reciprocal sum over a residue class modulo $2 \cdot 3^2 \cdots 29^2$

Let $a$ be an integer and $d' = 2 \prod_{i=2}^{10} p_i^2$, where $p_i$ is the $i$-th prime (so the
product runs over the primes $3, 5, \ldots, 29$). Then

$$
\sum_{\substack{10^{21} < n \le e^{100} \\ n \equiv a \pmod{d'}}} \frac{1}{n} < \frac{51.6882395}{d'}.
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [Explicit error in the harmonic partial sums](harmonic-partial-sum-error.md)

The numerical evaluation is specified under Expansion.

## Expansion

This node is still to be broken down. Bayless and Kinlaw state that its proof is nearly identical to
that of the [modulus with primes up to $23$](residue-class-reciprocal-sum-to-23.md): write
$n = d'k + a$, bound the sum over $k$ with the linked lemma, and evaluate numerically. A good expansion
states that step and the evaluation.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §4.2, Lemma 14, p. 11:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
