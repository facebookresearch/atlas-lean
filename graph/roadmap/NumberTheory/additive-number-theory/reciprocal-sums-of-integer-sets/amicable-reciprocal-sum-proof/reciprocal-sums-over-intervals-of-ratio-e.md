# Reciprocal sums over intervals of ratio $e$

For every real number $z > 0$,

$$
\sum_{z < n \le e z} \frac{1}{n} < 1 + \frac{1}{z},
$$

where $n$ runs over the positive integers in the interval and $e$ is the base of the natural logarithm.
Moreover, for every set $\mathcal S$ of positive integers,

$$
\sum_{\substack{z < n \le e z \\ s \mid n \text{ for some } s \in \mathcal S}} \frac{1}{n}
< \sum_{\substack{s \in \mathcal S \\ s \le e z}} \frac{1}{s}
+ \frac{1}{z} \, \#\{ s \in \mathcal S : s \le e z \}.
$$

For $z < 1$ the first bound is immediate. For $z \ge 1$, the terms with $z < n < z + 1$ contribute at
most $1/z$, and the terms with $z + 1 \le n \le e z$ are bounded by $\int_z^{ez} dt/t = 1$. For the
second bound, the sum is at most the sum over $s \in \mathcal S$ with $s \le e z$ of
$\sum_{z < n \le e z,\ s \mid n} 1/n = (1/s) \sum_{z/s < m \le e z/s} 1/m$, and the first bound with
$z/s$ in place of $z$ gives $(1/s)(1 + s/z)$ for each $s$.

## Depends on

All terminology is defined in the statement.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Lemma 2.2 and its
  proof, pp. 1504–1505. Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
