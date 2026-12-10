# Center and commutator subgroup of a nonabelian group of order p³

Let $C_p$ denote a cyclic group of order $p$. Let $p$ be a prime and let $G$ be a nonabelian group of order $p^3$, with center $Z = Z(G)$. Then:

1. $|Z| = p$;
2. the quotient group $G/Z$ is isomorphic to $C_p \times C_p$;
3. the commutator subgroup $[G, G]$ equals $Z$.

This includes $p = 2$.

## Depends on

- [Abelian group](../../group-basics/abelian-group.md), for the nonabelian condition
- [Center of a group](../../group-basics/group-center.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Commutator subgroup of a group](../../commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [A nontrivial finite p-group has nontrivial center](a-nontrivial-finite-p-group-has-nontrivial-center.md), so that $|Z| \in \{p, p^2, p^3\}$
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the possible orders of $Z$ and of $G/Z$
- [A group with a homomorphism to a cyclic group whose kernel is central is commutative](a-group-with-a-homomorphism-to-a-cyclic-group-with-central-kernel-is-commutative.md), applied to $G \to G/Z$, so that $G/Z$ is not cyclic; this excludes $|Z| = p^2$
- [A group of order p² is isomorphic to $C_p \times C_p$ or to $C_{p^2}$](a-group-of-order-p-squared-is-isomorphic-to-c-p-times-c-p-or-to-c-p-squared.md), for the noncyclic quotient $G/Z$ of order $p^2$
- [A quotient is abelian exactly when the normal subgroup contains the commutator subgroup](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/a-quotient-is-abelian-exactly-when-the-normal-subgroup-contains-the-commutator-subgroup.md), for $[G, G] \subseteq Z$, with $[G, G] \ne 1$ because $G$ is nonabelian

## Sources

- Keith Conrad, *Groups of order $p^3$*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/groupsp3.pdf> (copy read 10 December 2026), Lemma 3.2, p. 4, where $C_p$ is written $\mathbb{Z}/(p)$.
