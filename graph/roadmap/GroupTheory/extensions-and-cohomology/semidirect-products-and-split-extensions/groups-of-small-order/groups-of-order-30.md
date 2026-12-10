# Classification of groups of order 30

Let $C_n$ denote a cyclic group of order $n$, and let $a$, $b$ and $c$ generate $C_3$, $C_5$ and $C_2$. A homomorphism $\theta\colon C_2 \to \operatorname{Aut}(C_3 \times C_5)$ is determined by $\theta(c)$, and there are exactly four of them, with

$$
\theta(c)(a) = a^{\varepsilon}, \qquad \theta(c)(b) = b^{\delta} \qquad (\varepsilon, \delta \in \{1, -1\}).
$$

Up to isomorphism there are exactly four groups of order $30$: the four semidirect products $(C_3 \times C_5) \rtimes_\theta C_2$. They are pairwise nonisomorphic, their centres having orders $30$, $3$, $5$ and $1$ for $(\varepsilon, \delta) = (1, 1)$, $(1, -1)$, $(-1, 1)$ and $(-1, -1)$ respectively, and every group of order $30$ is isomorphic to one of them.

## Depends on

- [Cyclic group](../../../group-basics/cyclic-groups/cyclic-group.md), for $C_n$
- [Direct product of two groups](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for $C_3 \times C_5$
- [Automorphism group](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for $\operatorname{Aut}(C_3 \times C_5)$
- [Semidirect product of groups](../semidirect-product.md), for $(C_3 \times C_5) \rtimes_\theta C_2$
- [Center of a group](../../../group-basics/group-center.md), for the centres that distinguish the four groups
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the classification up to isomorphism

## Proof depends on

- [The number of Sylow p-subgroups is congruent to 1 modulo p](../../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for $s_3 \in \{1, 10\}$ and $s_5 \in \{1, 6\}$
- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for the same counts; counting elements of orders $3$ and $5$ shows that one of the counts is $1$
- [A unique Sylow p-subgroup is normal](../../../sylow-and-hall-subgroups/sylow-theorems/a-unique-sylow-subgroup-is-normal.md), so at least one of the Sylow subgroups of orders $3$ and $5$ is normal
- [The product of a subgroup and a normal subgroup](../../../group-basics/cosets-index-and-normality/product-with-normal-subgroup.md), so the product $H$ of the subgroups of orders $3$ and $5$ is a subgroup; its order is $15$ because their intersection is trivial
- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../../permutation-groups/symmetric-groups/cauchy-theorem-groups.md), for an involution outside the odd-order subgroup $H$, giving a complement
- [A group of order pq with p not dividing q − 1 is cyclic](../../../sylow-and-hall-subgroups/applications-of-the-sylow-theorems/groups-of-order-pq-with-p-not-dividing-q-minus-one-are-cyclic.md), for $H \cong C_3 \times C_5$
- [A subgroup of index two is normal](../../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md), since $H$ has index $2$
- [A group with a normal subgroup and a complement is a semidirect product](../a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), for $G \cong H \rtimes_\theta C_2$
- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md), for the automorphisms of order $2$ of $C_3$ and $C_5$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 5.15, pp. 82–83; p. 13 for the notation $C_n$.
