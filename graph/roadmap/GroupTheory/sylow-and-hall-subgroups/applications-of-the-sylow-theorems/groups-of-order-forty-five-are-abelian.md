# Every group of order 45 is abelian

Let $G$ be a group of order $45$. Then $G$ is abelian.

## Depends on

- [Abelian group](../../group-basics/abelian-group.md), for the conclusion

## Proof depends on

- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $n_3 \mid 5$ and $n_5 \mid 9$
- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), which then forces $n_3 = n_5 = 1$
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md), so the Sylow subgroups $P$ (of order $9$) and $Q$ (of order $5$) are normal
- [A group of order p² is abelian for a prime p](../../finite-p-groups/basic-structure-of-finite-p-groups/a-group-of-order-p-squared-is-abelian.md) and [A group of prime order is cyclic](../../group-basics/cyclic-groups/group-of-prime-order-is-cyclic.md), so $P$ and $Q$ are abelian
- [The product of a subgroup and a normal subgroup](../../group-basics/cosets-index-and-normality/product-with-normal-subgroup.md) and [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), since $PQ$ is a subgroup whose order is divisible by $9$ and $5$, so $PQ = G$
- [Elements of two normal subgroups with trivial intersection commute](../../group-basics/products-and-standard-examples/commuting-elements-of-disjoint-normal-subgroups.md), since $P \cap Q = \{1\}$ by Lagrange's theorem, so the elements of $P$ commute with those of $Q$

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 4.3, p. 6.
