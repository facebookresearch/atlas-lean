# Amicable pairs in $\mathcal A_3$

Let $\mathcal A_3$ be the set $A_3$ of the
[exceptional and residual classes of amicable pairs](../amicable-proof-classes.md): the
amicable numbers $n$ with neither $n$ nor $n'$ in $\mathcal A_0 \cup \mathcal A_1 \cup \mathcal A_2$
and $4 \nmid \sigma(n)$. The sum of $1/n$ over the amicable numbers $n$ such that at least one of
$n, n'$ is greater than $e^{300}$ and both $n$ and $n'$ lie in $\mathcal A_3$ is less than $0.349$.

## Depends on

- [Exceptional and residual classes of amicable pairs](../amicable-proof-classes.md)

## Proof depends on

The estimates and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance write $n = pm$ and $n' = p'm'$ with $p, p'$
the largest primes, to the first power. When $4 \nmid \sigma(n) = \sigma(n')$, both $m$ and $m'$ are
squares or doubles of squares, and $m, m'$ determine $n, n'$ (Pomerance, their reference [17],
step (v)). They bound $mm'$ by (3.8), count the pairs $m, m'$ of squares or doubled squares with
$mm' < x_k$ by at most $(4 + 2 \log x_k)\sqrt{x_k}$, and sum
$(4 + 2 \log x_k)\sqrt{x_k}/e^{k-1}$ over $k \ge 299$, a computation giving at most $0.349$. A good
expansion states the cited step, the count and the computation.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 3.4
  and its proof, p. 1513. Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
