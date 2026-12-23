# Lifting a free product through a quotient

Let $G,F_1,F_2$ be groups and let $q:G\to F_1\ast F_2$ be a surjective homomorphism with kernel $N$. For $i=1,2$ write $\iota_i:F_i\to F_1\ast F_2$ for the canonical map and let

$$
H_i=q^{-1}(\iota_i(F_i)).
$$

Then $H_1\cap H_2=N$, and the homomorphism

$$
H_1\ast_N H_2\longrightarrow G
$$

induced by the inclusions $H_i\hookrightarrow G$ is an isomorphism. The amalgam uses the inclusions of $N$ into both $H_i$.

## Depends on

- [Group homomorphism](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Kernel of a homomorphism from a group](../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Free product of monoids and groups](../../../GroupTheory/free-groups/free-products/free-product.md)
- [Amalgamated free product (pushout of groups)](../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md)
- [Isomorphism of groups](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Injectivity of the canonical factor map](../../../GroupTheory/presentations-and-decision-problems/products-extensions-and-words-in-presented-group/monoid-factors-embed-in-an-indexed-free-product/factor-injection.md)
- [Distinct factors of a free product intersect trivially](intersection-of-distinct-free-factors.md)
- [Normality of the kernel](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md)
- [Quotient group by a normal subgroup](../../../GroupTheory/group-basics/quotient-group.md)
- [Inducing a homomorphism on a quotient group](../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md)
- [First isomorphism theorem for groups](../../../GroupTheory/group-basics/first-isomorphism-groups.md)
- [Injectivity and triviality of the kernel](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/injective-iff-trivial-kernel.md)

## Expansion

Separate the normality of the common image of $N$ in $H_1\ast_N H_2$ and the identification of the quotient by that image with $(H_1/N)\ast(H_2/N)$ via the factor maps.

## Sources

- Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Universität Regensburg lecture notes, 29 July 2022, Definition 1.3.6, p. 33, for the universal properties of the free product and amalgamated free product. The lifting result is derived here.
