# Amicable pairs with a member in $\mathcal A_5$

Let $\mathcal A_5$ be the set $A_5$ of the
[exceptional and residual classes of amicable pairs](../amicable-proof-classes.md): the
amicable numbers $n$ with neither $n$ nor $n'$ in $\mathcal A_j$ for $j < 5$ and with
$m m' \le n/(10 L(n))$. The sum of $1/n$ over the amicable numbers $n$ such that at least one of
$n, n'$ is greater than $e^{1500}$ in the odd case and greater than $e^{750}$ in the even case, and at
least one of $n, n'$ lies in $\mathcal A_5$, is at most $3.469$.

## Depends on

- [Exceptional and residual classes of amicable pairs](../amicable-proof-classes.md)

## Proof depends on

The estimates and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance reduce to the three cases $m, m'$ odd,
$m \equiv m' \equiv 2 \pmod 4$ and $m \equiv m' \equiv 0 \pmod 4$, using that $\{m, m'\}$ determines
$\{n, n'\}$ as in the proof of their Proposition 3.4. In each case they bound the number of pairs by
partial summation, with the abundancy method of their Proposition 3.5 in the odd case and
subcases by the power of $2$ and divisibility by $5$ in the even cases, and finish with computed sums
over $k$ (the five subcases of the case $4 \mid m, m'$ give $1.5311$). This is long case work resting
on computation; a good expansion states each case and its computation.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 4.2
  and its proof, pp. 1517–1520. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
