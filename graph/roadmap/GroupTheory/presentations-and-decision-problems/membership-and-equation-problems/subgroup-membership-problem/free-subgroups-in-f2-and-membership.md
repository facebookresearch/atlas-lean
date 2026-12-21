# Free subgroups of every finite rank in F₂ and membership in their squares

For each integer $k\ge 0$, let $F_k$ be free on $a_1,\ldots,a_k$ and write $x,y$ for the basis of the target $F_2$. There are words $t_1,\ldots,t_k$ in $x,y$ and their inverses such that the homomorphism $\iota:F_k\to F_2$ sending $a_i$ to $t_i$ is injective. For $k=0$ the list is empty and the image is trivial.

The same choice of words works for every subgroup $P\le F_k\times F_k$. Put $J=\iota\times\iota$, the coordinatewise embedding into $F_2\times F_2$. On pairs of input words $u,v$, substitution of $t_i$ for $a_i$ and the inverse word for $a_i^{-1}$ computes a pair representing $J(u,v)$ and satisfies

$$
(u,v)\in P\quad\Longleftrightarrow\quad J(u,v)\in J(P).
$$

Membership here refers to the elements represented by the words. The substitution needs no description of $P$.

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Rank of a free group](../../../free-groups/reduced-words-and-normal-forms/free-group-rank.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Direct product of two groups](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Signed words](../../word-problem-for-groups/word.md)
- [Membership problem for a subset of a finitely generated group](../submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)

## Proof depends on

- [A free group on at least two generators contains free subgroups with arbitrarily large finite bases](../../../free-groups/free-groups-and-actions-on-trees/free-groups-contain-free-subgroups-of-large-finite-rank.md)
- [Universal property of the free group on a set](../../../free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md)
- [The image of a group homomorphism is a subgroup](../../../group-basics/homomorphism-image-subgroup.md)
- [Computable translation of signed words](../../word-problem-for-groups/exists-computable-word-translation.md)

## Expansion

Separate the choice of a subgroup of rank exactly $k$ from the computable translation of word pairs that preserves and reflects membership.

## Sources

- Matthias Aschenbrenner, Stefan Friedl and Henry Wilton, [*Decision problems for 3-manifolds and their fundamental groups*](https://arxiv.org/pdf/1405.6274v2), Geometry & Topology Monographs 19 (2015), 201–236; arXiv:1405.6274v2, §1.2.1, p. 5, for the conventions on words and their encoding. The membership-preserving embedding statement is derived here.
