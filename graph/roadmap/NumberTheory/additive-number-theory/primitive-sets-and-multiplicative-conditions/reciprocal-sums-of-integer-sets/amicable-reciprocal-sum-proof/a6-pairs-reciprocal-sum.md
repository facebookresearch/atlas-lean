# Amicable pairs with a member in $\mathcal A_6$

Let $\mathcal A_6$ be the set $A_6$ of the
[exceptional and residual classes of amicable pairs](../amicable-proof-classes.md): the
amicable numbers $n$ with neither $n$ nor $n'$ in $\mathcal A_j$ for $j < 6$ and with
$p > n^{3/4} L(n)$, where $p$ is the largest prime factor of $n$. The reciprocal sum of the even
amicable numbers $n$ such that at least one of $n, n'$ lies in $\mathcal A_6$ and at least one is
greater than $e^{750}$, plus the corresponding reciprocal sum over the odd amicable pairs with at least
one member greater than $e^{1500}$, is less than $2.061$.

## Depends on

- [Exceptional and residual classes of amicable pairs](../amicable-proof-classes.md)

## Proof depends on

The estimates and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance count the $n \in \mathcal A_6$ up to $t$
by writing $n'$ as a product of coprime prime powers and splitting off a divisor $D$ whose prime
factors exceed $31 L(n)$, so that $\gcd(D, \sigma(D)) = 1$ outside $\mathcal A_4$. They use the
congruence $\sigma(m) DM \equiv m \sigma(m) \pmod{\sigma(D)}$ from Pomerance (their reference [17]),
count its solutions, and integrate the count against $t^{-2}$ over the intervals $(e^{k-1}, e^k)$; the
computed contributions are less than $2.0020$ (even), $0.0581$ (odd, $1500 \le k \le 5000$) and
$3.1 \times 10^{-5}$ (odd, $k > 5000$). A good expansion states the cited congruence, the count and
the computations.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 4.3
  and its proof, pp. 1520–1521. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
