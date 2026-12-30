# Distinct distances, equal-distance quadruples and rigid motions

Let $P\subset\mathbb R^2$ be a set of $n\ge2$ points. Let $Q(P)$ be the set of the quadruples $(a,b,c,d)\in P^4$ with $|a-b|=|c-d|>0$. For an orientation-preserving rigid motion $g$ of the plane put $k_g=|P\cap g(P)|$, and for $k\ge2$ let $G_k$ be the set of the $g$ with $k_g\ge k$ and $G'_k$ the set of those that are not translations. The number of distinct positive distances between points of $P$ is called $\Delta(P)$.

1. $\Delta(P)\ge n^2(n-1)^2/|Q(P)|$.
2. $|Q(P)|=\sum_gk_g(k_g-1)=\sum_{k=2}^n(2k-2)\,|G_k|$, where the first sum is over all $g$ with $k_g\ge2$; there are finitely many. The translations contribute at most $n^2(n-1)$ to it.
3. Let $C>0$ be a constant with $|G'_k|\le Cn^3/k^2$ for $2\le k\le n$. Then

$$
|Q(P)|\le n^3(1+2C\log n)\qquad\text{and}\qquad\Delta(P)\ge\frac{n}{4(1+2C\log n)} .
$$

So a bound of the order $n^3/k^2$ for the number of motions with at least $k$ matches, with one constant for all sets $P$, gives a lower bound of the order $n/\log n$ for the number of distances.

## Depends on

- [Distance set of a finite point set](../../../../part-01/distinct-and-unit-distances/distance-set.md)

## Proof depends on

- [Cauchy–Schwarz for finite sums](../../../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md), for item 1

## Expansion

A good expansion proves the first item with the Cauchy–Schwarz inequality for the numbers of ordered pairs at each distance, and the second one with the unique motion that carries one of two segments of equal length to the other.

## Related topics

- [Erdős problem 95: energy of distance multiplicities](../../../../part-03/energy-of-distance-multiplicities/distance-energy-bound-holds.md): a bound $C_\varepsilon n^{3+\varepsilon}$ for the sum of the squares of the multiplicities

## Sources

- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, *Annals of Mathematics* 181 (2015), 155–190, <https://doi.org/10.4007/annals.2015.181.1.2>, in the numbering of arXiv:1011.4105v3, §2, Lemmas 2.1 and 2.4 and Propositions 2.2, 2.3 and 2.5 (not read; unverified). The form given here, with its constants, and its proof are derived here.
