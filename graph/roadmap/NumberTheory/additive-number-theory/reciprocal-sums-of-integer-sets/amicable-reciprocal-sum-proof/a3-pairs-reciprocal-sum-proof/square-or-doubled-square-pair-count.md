# Counting pairs of squares and doubled squares with bounded product

Let $\mathcal S$ be the set of positive integers that are squares or twice squares, and let $\mathcal S(x)$ be the number of
elements of $\mathcal S$ that are at most $x$. Then $\mathcal S(x) < 2\sqrt{x}$ for every real $x \ge 1$, and for every real
$x \ge 1$ the number of pairs $(m, m')$ of elements of $\mathcal S$ with $m m' < x$ is less than $(4 + 2 \log x)\sqrt{x}$.

## Proof depends on

This node has no prerequisites.

The proof: the squares up to $x$ number at most $\sqrt{x}$ and the doubled squares at most $\sqrt{x/2}$, and
$1 + 1/\sqrt{2} < 2$. For the pairs, fix $m \in \mathcal S$ with $m < x$; the number of $m' \in \mathcal S$ with $m' < x/m$ is
less than $2\sqrt{x/m}$, and summing $2\sqrt{x/m}$ over $m \in \mathcal S$, $m < x$, by partial summation against
$\mathcal S(t) < 2\sqrt{t}$ gives less than $(4 + 2 \log x)\sqrt{x}$.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>: the proof of Proposition 3.4, p. 1513
  (the bound on $\mathcal S(x)$ and the bound on the number of pairs, by partial summation). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
