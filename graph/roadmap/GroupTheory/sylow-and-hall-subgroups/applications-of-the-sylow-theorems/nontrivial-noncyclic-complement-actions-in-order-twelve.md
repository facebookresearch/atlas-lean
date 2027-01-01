# The nontrivial actions of C_2 times C_2 on C_3 give S_3 times C_2

Let $C_2$ and $C_3$ be [cyclic groups](../../group-basics/cyclic-groups/cyclic-group.md) of orders $2$ and $3$, respectively, and let $Q$ be the [direct product](../../group-basics/products-and-standard-examples/direct-product-of-groups.md) $C_2\times C_2$. There are exactly three nontrivial homomorphisms $\theta:Q\to\operatorname{Aut}(C_3)$ into the [automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md) of $C_3$. For any two such homomorphisms $\theta$ and $\theta'$, there is an automorphism $\alpha$ of $Q$ such that $\theta=\theta'\circ\alpha$. For each such $\theta$, its kernel is [isomorphic](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) to $C_2$, and the [semidirect product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) $C_3\rtimes_\theta Q$ is a [nonabelian group](../../group-basics/abelian-group.md) isomorphic to $S_3\times C_2$, where $S_3$ is the [symmetric group](../../automorphisms/automorphism-groups/symmetric-group.md) on three letters.

## Depends on

- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Symmetric group: the group of permutations of a set](../../automorphisms/automorphism-groups/symmetric-group.md)
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)

## Proof depends on

- [Compatible isomorphisms of the factors give an isomorphism of semidirect products](../../extensions-and-cohomology/semidirect-products-and-split-extensions/compatible-isomorphisms-of-factors-give-an-isomorphism-of-semidirect-products.md)
- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md)

## Expansion

- Prove that there are exactly three nontrivial homomorphisms $C_2\times C_2\to\operatorname{Aut}(C_3)$, each with kernel of order $2$ (stated without proof in Milne, 2025, *Group Theory*, version 4.01, Example 5.16, p. 83).
- Prove that any two nontrivial homomorphisms $C_2\times C_2\to\operatorname{Aut}(C_3)$ differ by an automorphism of $C_2\times C_2$ (stated without proof in Milne, 2025, *Group Theory*, version 4.01, Example 5.16, p. 83).
- Prove that for a nontrivial homomorphism $\theta\colon C_2\times C_2\to\operatorname{Aut}(C_3)$ the semidirect product $C_3\rtimes_\theta(C_2\times C_2)$ is isomorphic to $S_3\times\ker\theta$ (stated without proof in Milne, 2025, *Group Theory*, version 4.01, Example 5.16, p. 83).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 5.16, p. 83; Lemma 3.18, p. 49; table of small groups, p. 15.
