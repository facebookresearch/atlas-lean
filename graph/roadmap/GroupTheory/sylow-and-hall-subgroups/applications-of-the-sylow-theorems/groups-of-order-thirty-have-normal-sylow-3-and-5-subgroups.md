# A group of order 30 has a normal Sylow 3-subgroup and a normal Sylow 5-subgroup

Let $G$ be a group of order $30$. Then $G$ has a normal Sylow $3$-subgroup and a normal Sylow $5$-subgroup.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md), for Sylow subgroups
- [Normal subgroup](../../group-basics/normal-subgroup.md), for their normality

## Proof depends on

- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../permutation-groups/symmetric-groups/cauchy-theorem-groups.md), for an element $g$ of order $2$
- [A group action is a homomorphism to the symmetric group](../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md), for the left multiplication action $G \to \operatorname{Sym}(G)$; left multiplication by $g$ is a product of $15$ disjoint transpositions, an odd permutation
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md), for the sign homomorphism, whose composite with that action maps $G$ onto $\{\pm 1\}$
- [The kernel of a homomorphism from a group is a normal subgroup](../../group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md), so the kernel $N$, of order $15$, is normal in $G$
- [A group of order pq with p not dividing q − 1 is cyclic](groups-of-order-pq-with-p-not-dividing-q-minus-one-are-cyclic.md), since $3 \nmid 4$, so $N$ is cyclic and its Sylow $3$- and $5$-subgroups are normal in $N$
- [A normal Sylow subgroup of a normal subgroup is normal](normal-sylow-subgroup-of-a-normal-subgroup-is-normal.md), so they are normal in $G$, and they are Sylow subgroups of $G$ by their orders

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 5.9, p. 8.
