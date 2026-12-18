# Many prime factors: reciprocal sum over one exponential block

Let $k \ge 11$ be an integer, let $\omega(n)$ be the number of distinct prime factors of $n$, and let
$\log$ be the natural logarithm. Then

$$
\sum_{\substack{e^{k-1} < n < e^k \\ \omega(n) > 4 \log(k-1)}} \frac{1}{n}
< \frac{1}{24} \cdot \frac{(4 + k)^4}{(k - 1)^{4 \log 4}},
$$

where $n$ runs over the positive integers in the indicated range.

## Depends on

All terminology is defined in the statement.

## Proof depends on

The divisor-function bound is specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance write $\tau_4(n)$ for the number of ordered
factorizations of $n$ into four positive factors and note $\tau_4(n) \ge 4^{\omega(n)}$, so that
$1 < 4^{-4 \log(k-1)} \tau_4(n)$ for each $n$ in the sum. They then bound
$\sum_{n < e^k} \tau_4(n)/n$ by their Lemma 2.5, the inequality
$\sum_{n \le x} \tau_j(n)/n \le (j + \log x)^j / j!$ for $x \ge 1$, taken at $j = 4$, $x = e^k$; they
take that lemma from Kim and Pomerance (their reference [10], (4.9)). A good expansion states that
inequality from a source, or proves it, and the bound $\tau_4(n) \ge 4^{\omega(n)}$.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, the displayed chain
  in the proof of Proposition 3.2, p. 1510 (its $k$-th term, $k \ge K + 1$ with $K \ge 10$), with
  Lemma 2.5, pp. 1505–1506. Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
