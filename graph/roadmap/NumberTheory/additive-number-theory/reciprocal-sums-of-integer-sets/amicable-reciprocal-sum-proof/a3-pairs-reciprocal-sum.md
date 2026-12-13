# Amicable pairs in $\mathcal A_3$

Let $\mathcal A_3$ be as in [the Nguyen–Pomerance subfamilies](nguyen-pomerance-subfamilies.md): the
amicable numbers $n$ with neither $n$ nor $n'$ in $\mathcal A_0 \cup \mathcal A_1 \cup \mathcal A_2$
and $4 \nmid \sigma(n)$. The sum of $1/n$ over the amicable numbers $n$ such that at least one of
$n, n'$ is greater than $e^{300}$ and both $n$ and $n'$ lie in $\mathcal A_3$ is less than $0.349$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](nguyen-pomerance-subfamilies.md)

## Proof depends on

- [The cofactors of an amicable pair in $\mathcal A_3$ are squares or doubled squares](a3-pairs-reciprocal-sum-proof/a3-cofactors-square-or-doubled-square.md), for $m$ and $m'$ in the set $\mathcal S$ of squares and doubled squares
- [The product of the cofactors of a large amicable pair](a3-pairs-reciprocal-sum-proof/a3-cofactor-product-bound.md), for the bound on $m m'$
- [Counting pairs of squares and doubled squares with bounded product](a3-pairs-reciprocal-sum-proof/square-or-doubled-square-pair-count.md), for the number of pairs $m, m'$ with $m m' < x_k$
- [The numerical sum for the amicable pairs in $\mathcal A_3$](a3-pairs-reciprocal-sum-proof/a3-reciprocal-sum-computation.md), for the sum over $k \ge 299$

## Expansion

This node is still to be broken down. Two steps remain to be stated and linked:

- that the cofactors $m, m'$ determine the pair $n, n'$, which Nguyen and Pomerance take from Pomerance, *On amicable
  numbers*, in *Analytic number theory*, Springer, 2015, pp. 321–327 (their reference [17]), step (v);
- the bound $m m' < x_k$ for $e^{k-1} < n < e^k$, from the bound on $m m'$ and the multiplier $n' < (\mu_k - 1)n$ of
  Nguyen and Pomerance's §3.2, with $x_k$ as on the page on the numerical sum.

With these, the number of pairs with $e^{k-1} < n < e^k$ is less than $(4 + 2 \log x_k)\sqrt{x_k}$, each contributes less
than $1/e^{k-1}$, and the sum over $k \ge 299$ is the numerical sum.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 3.4
  and its proof, p. 1513. Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
