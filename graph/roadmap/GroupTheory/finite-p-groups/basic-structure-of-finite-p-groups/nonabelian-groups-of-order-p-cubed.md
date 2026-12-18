# Nonabelian groups of order p³ for an odd prime p

Let $C_n$ denote a cyclic group of order $n$. Let $p$ be an odd prime. Up to isomorphism there are exactly two nonabelian groups of order $p^3$:

1. the semidirect product $C_{p^2} \rtimes C_p$ with presentation $\langle a, b \mid a^{p^2} = b^p = 1,\ bab^{-1} = a^{1+p} \rangle$, which has elements of order $p^2$;
2. the semidirect product $(C_p \times C_p) \rtimes C_p$ with presentation $\langle a, b, c \mid a^p = b^p = c^p = 1,\ cac^{-1} = ab,\ ab = ba,\ bc = cb \rangle$, in which every element other than $1$ has order $p$.

This node is still to be broken down into the steps of the classification.

## Depends on

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the classification up to isomorphism
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for $C_p \times C_p$

- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), for the two semidirect products
- [Abelian group](../../group-basics/abelian-group.md), for the nonabelian condition
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for the cyclic factors
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md), for the element orders that distinguish the two groups
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md), for the presentations

## Proof depends on

- [Center and commutator subgroup of a nonabelian group of order p³](center-and-commutator-subgroup-of-a-nonabelian-group-of-order-p-cubed.md), for $|Z(G)| = p$ and $G/Z(G) \cong C_p \times C_p$
- [A group of order pⁿ has a normal subgroup of order pᵐ for each m ≤ n](a-group-of-order-p-to-the-n-has-a-normal-subgroup-of-order-p-to-the-m-for-each-m-at-most-n.md), for a normal subgroup of order $p^2$
- [A group with a normal subgroup and a complement is a semidirect product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), to write $G$ as a semidirect product of a normal subgroup of order $p^2$ and a complement of order $p$
- [Semidirect products by a finite cyclic group with conjugate images are isomorphic](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-products-by-a-finite-cyclic-group-with-conjugate-images-are-isomorphic.md), to identify the semidirect products for different actions
- [Sylow p-subgroups are conjugate](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroups-are-conjugate.md), for the conjugacy of the subgroups of order $p$ of $\operatorname{Aut}(C_p \times C_p) \cong \mathrm{GL}_2(\mathbb{F}_p)$
- [Upper unitriangular matrices form a Sylow p-subgroup of GL_n(F_p)](../../sylow-and-hall-subgroups/applications-of-the-sylow-theorems/unitriangular-matrices-form-a-sylow-subgroup-of-gl-n-over-f-p.md), for the Sylow $p$-subgroups of $\mathrm{GL}_2(\mathbb{F}_p)$, of order $p$

## Expansion

A good expansion has pages for:

1. a subgroup of index equal to the smallest prime dividing the group order is normal (Milne, Exercise 4-5), giving the normal subgroup $\langle a \rangle$ of order $p^2$ in case 1;
2. in a group of class at most $2$, $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$, so for odd $p$ the map $x \mapsto x^p$ is a homomorphism into $Z(G)$ and an element of order $p$ lies outside $\langle a \rangle$ (Milne, Example 5.17, p. 84);
3. in case 2, that a normal subgroup of order $p^2$ is isomorphic to $C_p \times C_p$ and has a complement of order $p$ (Milne, Example 5.17), and the identification of the actions through the Sylow $p$-subgroups of $\mathrm{GL}_2(\mathbb{F}_p)$;
4. the two groups are nonabelian and not isomorphic, distinguished by the existence of elements of order $p^2$;
5. for $p = 2$, the nonabelian groups of order $8$ are the dihedral group and the quaternion group (Milne, Example 4.21, p. 63), as a separate statement.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Examples 3.14 and 3.15, p. 48, the paragraph after them, p. 49, and Example 5.17, pp. 83–84; p. 13 for the notation $C_n$.
