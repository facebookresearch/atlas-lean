# Refined bound for reciprocal sums of smooth numbers

Let $x > y \ge 2$ and $0 < s < 1$. Write $P(n)$ for the largest prime factor of $n$ (with $P(1) = 0$),
and let $S(x, y)$ be the sum of $1/n$ over the integers $n > x$ with $P(n) \le y$. Then for every
$y_0$ with $2 \le y_0 < y$,

$$
S(x, y) \le x^{-s} \exp\Bigl(\frac{y_0^{1-s}}{y_0^{1-s} - 1} \sum_{y_0 < p \le y} \frac{1}{p^{1-s}}\Bigr)
\prod_{p \le y_0} \Bigl(1 + \frac{1}{p^{1-s} - 1}\Bigr),
$$

where $p$ runs over the primes in the indicated ranges.

## Depends on

All terminology is defined in the statement.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Lemma 2.9, second
  inequality, and its proof, p. 1507 (from $S(x, y) \le x^{-s} \zeta(1 - s, y)$, the inequality
  $1 + \alpha < e^{\alpha}$ for $\alpha > 0$, and the decrease of $z^{1-s}/(z^{1-s} - 1)$ for $z \ge 2$).
  Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
