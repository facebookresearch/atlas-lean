# Even amicable numbers of moderate size

The sum of $1/n$ over the even
[amicable numbers](../../../arithmetic-functions/perfect-numbers/amicable-numbers.md) $n$ with
$10^{14} < n < e^{750}$ is less than $143.736$.

## Depends on

- [Amicable numbers](../../../arithmetic-functions/perfect-numbers/amicable-numbers.md)

## Proof depends on

The estimates and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance prove, for every integer $K \ge 50$, that
the even amicable numbers in $(10^{14}, e^K)$ have reciprocal sum less than $0.20003K - 6.287$, and
take $K = 750$. They split by the power of $2$ dividing $n$: their Proposition 3.6 (numbers with
$2 \,\|\, n$, $5 \nmid n$ and $h(n) > 2$, using an Euler-product computation at $j = 35$), the bound
(3.13) for $2 \,\|\, n$ and $5 \mid n$, and the cases $2^2 \,\|\, n$, $2^3 \,\|\, n$ and $2^4 \mid n$.
These use their Corollary 2.1, their Remark 3.1 (only pairs of the same parity, and the result of Lee,
their reference [11], that no member of an even–even pair is divisible by $3$) and their
Corollary 3.1. A good expansion states Proposition 3.6 and these cases, with the computation.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, display (3.14),
  p. 1516, from §3.5 and Proposition 3.6, pp. 1515–1516. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
