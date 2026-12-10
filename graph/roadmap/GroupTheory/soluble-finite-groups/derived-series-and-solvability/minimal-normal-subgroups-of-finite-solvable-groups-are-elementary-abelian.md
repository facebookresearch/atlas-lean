# Minimal normal subgroups of finite solvable groups are elementary abelian

Let $G$ be a nontrivial finite [solvable group](../solvable-group.md), and let $N$ be a [minimal normal subgroup](../../periodic-and-locally-finite-groups/centralizer-dimension-of-locally-finite-groups/is-minimal-normal.md) of $G$: a nontrivial normal subgroup that contains no normal subgroup of $G$ other than $1$ and $N$. Then there are a prime $p$ and an integer $k \ge 1$ such that $N$ is isomorphic to the [direct product](../../group-basics/products-and-standard-examples/direct-product-of-groups.md) $(\mathbb{Z}/p\mathbb{Z})^k$ of $k$ copies of the [cyclic group](../../group-basics/cyclic-groups/cyclic-group.md) of order $p$.

## Depends on

- [Solvable group](../solvable-group.md), for the hypothesis on $G$
- [Minimal normal subgroups](../../periodic-and-locally-finite-groups/centralizer-dimension-of-locally-finite-groups/is-minimal-normal.md), for $N$
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for the power $(\mathbb{Z}/p\mathbb{Z})^k$
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for $\mathbb{Z}/p\mathbb{Z}$

## Proof depends on

- [A group that embeds in a solvable group is solvable](a-group-embedding-in-a-solvable-group-is-solvable.md), for the solvability of $N$
- [Derived series](derived-series.md), since the commutator subgroup $N'$ of the nontrivial solvable group $N$ is proper
- [Terms of the derived series are characteristic](terms-of-the-derived-series-are-characteristic.md), so that $N'$ is normal in $G$, hence trivial and $N$ is abelian
- [Invariant factor decomposition of finite abelian groups](../../abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md), for a finite abelian group in which every element satisfies $x^p = 1$

## Sources

- K. Conrad, *Subgroup series II*, expository note, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries2.pdf>, Theorem 2.4(1), p. 2, with its proof on pp. 2–3.
