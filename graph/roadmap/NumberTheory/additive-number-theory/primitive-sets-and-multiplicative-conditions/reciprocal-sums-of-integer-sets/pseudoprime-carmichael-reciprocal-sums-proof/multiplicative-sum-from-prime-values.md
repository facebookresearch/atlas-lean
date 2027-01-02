# Partial sums of a multiplicative function from its prime values

Let $f$ be a multiplicative function with $f(n) \ge 0$ for all $n$, and suppose there are constants
$A$ and $B$ such that for every real $x > 1$

$$
\sum_{p \le x} f(p) \log p \le A x
\qquad\text{and}\qquad
\sum_{p} \sum_{\alpha \ge 2} \frac{f(p^\alpha)}{p^\alpha} \log p^\alpha \le B,
$$

where $p$ runs over the primes and $\log$ is the natural logarithm. Then for every real $x > 1$,

$$
\sum_{n \le x} f(n) \le (A + B + 1) \frac{x}{\log x} \sum_{n \le x} \frac{f(n)}{n}.
$$

## Depends on

All terminology is defined in the statement.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §2, Lemma 8, p. 4, which
  cites De Koninck and Luca, *Analytic Number Theory: Exploring the Anatomy of Integers*, Lemma 9.6:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
