# Solymosi–Vu's three-dimensional distinct-distances lower bound

There are absolute constants $c>0$ and an integer $n_0\ge 2$ such that every
set $A$ of $n\ge n_0$ distinct points in Euclidean $\mathbb R^3$ determines
at least $cn^{0.5643}$ distinct positive distances. The counted values are
$\lVert x-y\rVert_2$ for distinct $x,y\in A$. No assumption on the affine
span or distribution of $A$ is needed.

## Depends on

- [Distance set of a finite point set](../../../../part-01/distinct-and-unit-distances/distance-set.md).

## Proof depends on

- [Tardos's planar pinned distinct-distances bound](tardos-planar-pinned-distances.md), for the starting exponent.
- [Solymosi–Vu's dimension transfer for distinct distances](solymosi-vu-distinct-distances-dimension-transfer.md), Theorem 1.2(a).

## Expansion

The paragraph after Theorem 1.2 on p. 114 uses Tardos's planar exponent
$0.8635$ and the transfer from $d_0=2$ to $d=3$ to prove Theorem 1.1(a).
The transfer uses an actual lower-dimensional slice and a separate estimate
for the original set. It is not an application of a plane bound to a
projection of the three-dimensional set.

Derived here, not stated by the cited sources: as an exact check of the
rounding in that paragraph, the transfer exponent is
$6/(6+4/0.8635)=5181/9181>0.5643$.

## Remarks

Counting zero as in [TOPP 39](minimum-number-of-distinct-distances.md) only
increases the count. This lower bound is not an exact asymptotic order.

## Sources

- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, Theorems 1.1(a) and 1.2(a) and the paragraph following Theorem 1.2, p. 114. For the recursion and its geometric input, see §2.1, pp. 116–117, §3, Lemma 3.5, p. 119, and §4, pp. 119–122.
