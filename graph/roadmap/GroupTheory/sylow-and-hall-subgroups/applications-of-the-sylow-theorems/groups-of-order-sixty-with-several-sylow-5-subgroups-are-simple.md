# A group of order 60 with more than one Sylow 5-subgroup is simple

Let $G$ be a group of order $60$ that has more than one Sylow $5$-subgroup. Then $G$ is simple.

## Depends on

- [Simple group](../../group-basics/simple-group.md), for simplicity
- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md), for Sylow $5$-subgroups

## Proof depends on

- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md) and [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for $n_5 = 6$, and in a quotient of order $20$ for a unique Sylow $5$-subgroup
- [Sylow p-subgroups are conjugate](../sylow-theorems/sylow-subgroups-are-conjugate.md), since a normal subgroup $N$ of order divisible by $5$ contains all six Sylow $5$-subgroups of $G$
- [A finite group with k subgroups of prime order p has k(p − 1) elements of order p](count-of-elements-of-prime-order.md), so such an $N$ has at least $25$ elements, hence order $30$
- [A group of order 30 has a normal Sylow 3-subgroup and a normal Sylow 5-subgroup](groups-of-order-thirty-have-normal-sylow-3-and-5-subgroups.md), which contradicts six Sylow $5$-subgroups in $N$; so a proper nontrivial normal subgroup has order $2$, $3$, $4$, $6$ or $12$
- [A group of order pq with p < q has a normal Sylow q-subgroup](groups-of-order-pq-have-a-normal-sylow-q-subgroup.md), [A group of order 12 has a normal Sylow 2-subgroup or a normal Sylow 3-subgroup](groups-of-order-twelve-have-a-normal-sylow-subgroup.md) and [A normal Sylow subgroup of a normal subgroup is normal](normal-sylow-subgroup-of-a-normal-subgroup-is-normal.md), which reduce the orders $6$ and $12$ to a normal subgroup of order $3$ or $4$
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md) and [A group of order pq with p not dividing q − 1 is cyclic](groups-of-order-pq-with-p-not-dividing-q-minus-one-are-cyclic.md): for a normal subgroup $N$ of order $2$, $3$ or $4$, the quotient $G/N$ of order $30$, $20$ or $15$ has a normal subgroup of order $5$
- [Correspondence theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md), since the preimage of that subgroup is a proper normal subgroup of $G$ of order divisible by $5$, which was excluded
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the possible orders of normal subgroups

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 9.3, p. 17, with its proof on pp. 17–18.
