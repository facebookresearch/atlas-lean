# Odd amicable pairs in $\mathcal A_5$: contribution

With $\mathcal A_5$ as in [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md), the sum of
$1/n + 1/n'$ over the odd amicable pairs $\{n, n'\}$ with at least one member in $\mathcal A_5$ and at least
one member greater than $e^{1500}$ is less than $0.3387$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Odd amicable pairs in $\mathcal A_5$: counting function](odd-pairs-a5-count.md)
- [Odd amicable pairs in $\mathcal A_5$: the computed series](odd-pairs-a5-series.md)

The multipliers and the partial summation are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance split the range into $e^{1500} < n < e^{5000}$, with
multiplier $2.5$ because there $h(n), h(n') \le 2.5$ by their (3.12) (p. 1514), and $n > e^{5000}$, with multiplier
$\mu_k$ ($k = \lceil \log n \rceil$; §3.2, p. 1511) and $\mu_k < 1.3 \log(1 + 4 \log k)$ by their (3.4) (p. 1510).
They pass the condition $m m' \le n/(10 L(n))$ to the larger member with the factor $1.5$, resp. $\mu_k - 1$, note
that both members exceed $e^{1499}$ ($e^{4998}$ in the upper range), and bound the sum by partial summation, (4.1),
in terms of the counting function, before evaluating with the computed series. The counting rests on the pair
$\{m, m'\}$ determining $\{n, n'\}$, which they take from Pomerance's earlier paper (their reference [17], step (v);
quoted in the proof of their Proposition 3.4, p. 1513). A good expansion states the multiplier steps, (3.12) and
(3.4) from a source or proof, the uniqueness step, and the partial summation.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.2, pp. 1517–1518 (the odd–odd case). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
