# Reciprocal sum over a residue class modulo $2 \cdot 3^2 \cdots 23^2$

Let $a$ be an integer and $d = 2 \prod_{i=2}^{9} p_i^2$, where $p_i$ is the $i$-th prime (so the product
runs over the primes $3, 5, \ldots, 23$). Then

$$
\sum_{\substack{10^{19} < n \le e^{100} \\ n \equiv a \pmod d}} \frac{1}{n} < \frac{56.25587}{d}.
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [Explicit error in the harmonic partial sums](harmonic-partial-sum-error.md)

The numerical evaluation is specified under Expansion.

## Expansion

This node is still to be broken down. Bayless and Kinlaw take $a \in \{0, \ldots, d - 1\}$, write
$n = dk + a$ with $b < k \le c$ for $b = (10^{19} - d + 1)/d$ and $c = e^{100}/d$, and bound the sum by
$\frac1d\bigl(100 - \log(10^{19} - d + 1) + \frac1c + \frac1b\bigr)$ with the linked lemma; the numerical
value of this expression gives the constant. A good expansion states that step and the evaluation. A
bound of the same kind for the class of $p$ modulo $p\,\ell_2(p)$ in a window $(e^k, e^{k+1}]$ is the
[reciprocal sum over a residue class in an exponential window](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/sum-inv-mod-eq-order-of-le.md).

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §2, Lemma 4 and its proof,
  p. 3: <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
