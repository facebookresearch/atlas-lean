# Impagliazzo–Paturi: the exponents of k-SAT increase infinitely often

Impagliazzo and Paturi proved that if 3-SAT requires exponential time, then the exponents of k-SAT increase infinitely often with k and stay a factor 1 minus order 1/k below their limit.

**Theorem (Impagliazzo–Paturi, 2001).** For $k \ge 3$ let $s_k = \inf\{\delta \ge 0 : k\text{-SAT on } n \text{ variables can be solved in time } O(2^{\delta n})\}$, and let $s_\infty = \lim_{k \to \infty} s_k$, which exists because $s_k$ is nondecreasing and bounded by $1$. If the Exponential Time Hypothesis holds, that is $s_3 > 0$, then there is a constant $d > 0$ such that

$$
s_k \le \left(1 - \frac{d}{k}\right) s_\infty \quad \text{for all } k \ge 3 .
$$

In particular $s_k < s_\infty$ for every $k$, so the sequence $(s_k)$ increases infinitely often.

## Expansion

The proof shows that a $k$-CNF can be reduced to $k'$-CNFs with $k' < k$ at small cost in the exponent: by the sparsification lemma assume the $k$-CNF has $O(n)$ clauses; then a random-restriction and critical-clause argument in the style of Paturi–Pudlák–Zane shows that most satisfying-assignment structure is captured after fixing a fraction $\Theta(1/k)$ of the variables, and the remaining formula has small width relative to $k$. Combining with the definition of $s_\infty$ as a limit yields $s_k \le (1 - d/k)s_\infty$, using $s_\infty > 0$, which follows from $s_3 > 0$.

Key unstated prerequisites needed before this node is ready for formalization:

- The exponents $s_k$, the Exponential Time Hypothesis and the limit $s_\infty$.
- The sparsification lemma.
- Critical-clause analysis of satisfying assignments of sparse $k$-CNFs.

## Depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](exponential-time-hypothesis-and-strong.md)

## Proof depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](exponential-time-hypothesis-and-strong.md)
- [Impagliazzo–Paturi–Zane sparsification lemma](impagliazzo-paturi-zane-sparsification.md)

## Sources

- R. Impagliazzo and R. Paturi, "On the complexity of k-SAT", Journal of Computer and System Sciences 62(2) (2001), 367–375, [doi:10.1006/jcss.2000.1727](https://doi.org/10.1006/jcss.2000.1727) (main theorem).
