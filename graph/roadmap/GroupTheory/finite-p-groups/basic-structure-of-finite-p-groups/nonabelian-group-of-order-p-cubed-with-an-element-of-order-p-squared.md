# A nonabelian group of order p³ with an element of order p² is C_{p²} ⋊ C_p

Let $p$ be an odd prime and $G$ a nonabelian group of order $p^3$ that has an element $a$ of order $p^2$. Then $G$ is isomorphic to the semidirect product $C_{p^2} \rtimes C_p$ with presentation $\langle a, b \mid a^{p^2} = b^p = 1,\ bab^{-1} = a^{1+p} \rangle$.

The source's proof: $N = \langle a \rangle$ has index $p$, the smallest prime dividing $\lvert G \rvert$, so it is normal. Since $G$ is nonabelian, $\lvert Z(G) \rvert = p$ and $G/Z(G) \cong C_p \times C_p$, so $(xy)^p = x^p y^p$ and $x \mapsto x^p$ is a homomorphism with image in $Z(G)$; its kernel has order at least $p^2$, while $N$ contains only $p - 1$ elements of order $p$, so some element $b$ of order $p$ lies outside $N$. Hence $G = \langle a \rangle \rtimes \langle b \rangle$, and the nontrivial homomorphisms $C_p \to \operatorname{Aut}(C_{p^2})$ give isomorphic groups.

## Depends on

- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [A subgroup whose index is the smallest prime factor of the group order is normal](../../permutation-groups/group-actions/index-smallest-prime-factor-subgroup-is-normal.md), for the normality of the subgroup of order $p^2$
- [Center and commutator subgroup of a nonabelian group of order p³](center-and-commutator-subgroup-of-a-nonabelian-group-of-order-p-cubed.md), for $|Z(G)| = p$ and $G/Z(G) \cong C_p \times C_p$
- [Power of a product in a group whose central quotient is commutative](power-of-a-product-when-the-central-quotient-is-commutative.md)
- [A group with a normal subgroup and a complement is a semidirect product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), to write $G$ as a semidirect product of a normal subgroup of order $p^2$ and a complement of order $p$
- [Semidirect products by a finite cyclic group with conjugate images are isomorphic](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-products-by-a-finite-cyclic-group-with-conjugate-images-are-isomorphic.md), to identify the semidirect products for different actions

## Sources

- J. S. Milne, *Group Theory*, version 4.00 (June 23, 2021), course notes, <https://www.jmilne.org/math/CourseNotes/gt.html>; read in a copy of that version: paragraph 3.14 (the group and its presentation), Lemma 3.19, and §5, paragraph 5.17, second case, with Exercise 4-5.
