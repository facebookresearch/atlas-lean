# Solymosi–Vu's three-dimensional distinct-distances lower bound

There are absolute constants $c>0$ and $n_0$ such that every set of $n\ge n_0$ distinct points in Euclidean $\mathbb R^3$ determines at least $c n^{0.5643}$ distinct distances. Counting zero as in TOPP 39 can only increase the count. This is the published estimate of Solymosi and Vu, not a claim of an exact asymptotic order.

## Depends on

- [Distance set of a finite point set](../../../../part-01/distinct-and-unit-distances/distance-set.md).

## Proof depends on

Use the dimension-transfer estimate in Solymosi–Vu, Theorem 1.2(a), with starting dimension $d_0=2$ and output dimension $d=3$. The paper uses Tardos's planar exponent $0.8635$ as input and obtains Theorem 1.1(a). The transfer estimate is needed because the point set in three dimensions need not lie in a plane.

## Expansion

Separate the lower-dimensional distance input from the dimension-transfer theorem. Section 2 derives Theorem 1.2(a) from Theorem 2.1. The sphere-intersection argument is in §3, Lemma 3.5, and the proof of Theorem 2.1 in §4. Do not infer the three-dimensional estimate by applying a planar theorem directly to a projection.

## Sources

- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, Theorem 1.1(a), Theorem 1.2(a) and the paragraph following it, p. 114; §2 for the recursion, §3, Lemma 3.5, p. 119, and §4, proof of Theorem 2.1, pp. 119–122.
