# A group of order 105 has a normal Sylow 5-subgroup and a normal Sylow 7-subgroup

Let $G$ be a group of order $105$. Then $G$ has a normal Sylow $5$-subgroup and a normal Sylow $7$-subgroup. Equivalently, $G$ has exactly one subgroup of order $5$ and exactly one subgroup of order $7$.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md), for Sylow subgroups
- [Normal subgroup](../../group-basics/normal-subgroup.md), for their normality
- [Subgroup](../../group-basics/subgroup.md), for subgroups of order $5$ and $7$

## Proof depends on

- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md) and [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for $n_5 \in \{1, 21\}$ and $n_7 \in \{1, 15\}$
- [A finite group with k subgroups of prime order p has k(p − 1) elements of order p](count-of-elements-of-prime-order.md), since $n_5 = 21$ and $n_7 = 15$ would give $84 + 90 > 105$ elements of order $5$ or $7$, so $n_5 = 1$ or $n_7 = 1$
- [The product of a subgroup and a normal subgroup](../../group-basics/cosets-index-and-normality/product-with-normal-subgroup.md) and [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for a subgroup $H$ of order $35$ made of a normal Sylow subgroup and a Sylow subgroup for the other prime
- [A group action is a homomorphism to the symmetric group](../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md) and [The kernel of the action on cosets is the normal core](../../permutation-groups/group-actions/kernel-of-action-on-cosets-is-normal-core.md), since the action on the $3$ cosets of $H$ has a kernel $K \le H$ of index dividing $\gcd(6, 105) = 3$, so $K = H$ and $H$ is normal
- [A group of order pq with p not dividing q − 1 is cyclic](groups-of-order-pq-with-p-not-dividing-q-minus-one-are-cyclic.md), since $5 \nmid 6$, so $H$ is cyclic and its Sylow subgroups are normal in $H$
- [A normal Sylow subgroup of a normal subgroup is normal](normal-sylow-subgroup-of-a-normal-subgroup-is-normal.md), so the Sylow $5$- and $7$-subgroups of $H$, which are Sylow subgroups of $G$, are normal in $G$
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md) and [Sylow p-subgroups are conjugate](../sylow-theorems/sylow-subgroups-are-conjugate.md), for the equivalence between a normal Sylow subgroup and a unique subgroup of its order

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 5.11, p. 8, with its proof on pp. 8–9.
