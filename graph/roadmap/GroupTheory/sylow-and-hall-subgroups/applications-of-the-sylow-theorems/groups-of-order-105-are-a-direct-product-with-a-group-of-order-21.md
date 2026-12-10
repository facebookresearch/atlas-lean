# Every group of order 105 is the direct product of a cyclic group of order 5 and a group of order 21

Let $G$ be a group of order $105$. Then there is a group $H$ of order $21$ such that $G$ is isomorphic to the direct product $\mathbb{Z}/5\mathbb{Z} \times H$.

## Depends on

- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for $\mathbb{Z}/5\mathbb{Z} \times H$
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the isomorphism
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for the additive group $\mathbb{Z}/5\mathbb{Z}$, cyclic of order $5$

## Proof depends on

- [A group of order 105 has a normal Sylow 5-subgroup and a normal Sylow 7-subgroup](groups-of-order-105-have-normal-sylow-5-and-7-subgroups.md), for the normal subgroups $N_5$ and $N_7$ of orders $5$ and $7$
- [Finite groups have subgroups of every prime-power order dividing their order (Sylow existence)](../sylow-existence.md), for a subgroup $P$ of order $3$
- [The product of a subgroup and a normal subgroup](../../group-basics/cosets-index-and-normality/product-with-normal-subgroup.md) and [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the subgroup $H = N_7 P$ of order $21$ and for $G = N_5 H$
- [Conjugation homomorphism from a group to its automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md), for the action of $H$ on the normal subgroup $N_5$ by conjugation, a homomorphism $H \to \operatorname{Aut}(N_5)$
- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md) and [A group of prime order is cyclic](../../group-basics/cyclic-groups/group-of-prime-order-is-cyclic.md), since $\operatorname{Aut}(N_5) \cong (\mathbb{Z}/5\mathbb{Z})^\times$ has order $4$, prime to $21$, so that homomorphism is trivial and the elements of $N_5$ commute with those of $H$
- [Recognition of a group as the direct product of two normal subgroups](../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md), since then $H$ is normal in $G = N_5 H$ as well, $N_5 \cap H = \{1\}$, and $G \cong N_5 \times H$ with $N_5 \cong \mathbb{Z}/5\mathbb{Z}$

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 5.12, p. 9.
