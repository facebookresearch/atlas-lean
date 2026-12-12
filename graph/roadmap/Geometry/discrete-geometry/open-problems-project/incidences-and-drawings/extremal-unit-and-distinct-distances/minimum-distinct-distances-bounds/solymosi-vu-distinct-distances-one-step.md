# The one-dimension recurrence for distinct distances

Fix an integer $d\ge 3$ and a real number $\alpha>0$. For $j\in\{d-1,d\}$
and an integer $n\ge 1$, let $t_j(n)$ be the minimum, over sets $A$ of
$n$ distinct points in Euclidean $\mathbb R^j$, of the largest number of
distinct distances from one point $v\in A$ to points in $A\setminus\{v\}$.
Let $g_j(n)$ be the minimum over the same sets of the number of distinct
positive distances among all pairs. Choose either $h_j=t_j$ in both dimensions or
$h_j=g_j$ in both dimensions.

Suppose there are $c_0>0$ and an integer $n_0\ge 2$ such that
$h_{d-1}(n)\ge c_0 n^\alpha$ for every integer $n\ge n_0$. Then there are
$c>0$ and an integer $N\ge 2$, depending only on $d,\alpha,c_0,n_0$, such
that for every integer $n\ge N$,

$$
h_d(n)\ge c\,n^{d\alpha/(d\alpha+d-1)}.
$$

## Depends on

- [Number of distinct distances from a point](../../../../part-01/distinct-and-unit-distances/distinct-distances-from.md).
- [Minimum number of distinct distances](../../../../part-01/distinct-and-unit-distances/minimal-distinct-distances.md).

## Proof depends on

- [The hyperplane concentration bound for distinct distances](solymosi-vu-hyperplane-concentration.md).
- [Weighted AM–GM inequality](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md).

## Expansion

For an $n$-point set in $\mathbb R^d$, let $m$ be the maximum number of its
points in a single affine hyperplane. Theorem 2.1 supplies lower bounds
proportional to $n/m^{(d-1)/d}$ and to $h_{d-1}(m)$. Section 2.1 uses
weighted AM–GM on $n/m^{(d-1)/d}$ and $m^\alpha$. With weight
$\theta=d\alpha/(d\alpha+d-1)$ on the first term, the geometric mean is
$n^\theta$, because $-\theta(d-1)/d+(1-\theta)\alpha=0$.

Derived here, not stated by the cited sources: the asymptotic input can
be applied uniformly at the possibly small slice size $m$. For $n\ge 2$
some hyperplane contains two distinct points, so $m\ge 2$. For
$2\le m<n_0$ both distance minima are at least one; replacing $c_0$ by
$\min\{c_0,n_0^{-\alpha}\}$ handles those cases.

## Sources

- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, §2, pp. 115–116, and §2.1, Corollary 2.3 and its proof, p. 116.
