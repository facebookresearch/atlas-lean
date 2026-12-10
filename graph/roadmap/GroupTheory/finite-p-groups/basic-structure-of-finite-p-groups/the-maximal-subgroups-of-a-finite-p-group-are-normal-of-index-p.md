# The maximal subgroups of a finite p-group are normal of index p

Let $p$ be a prime and let $G$ be a group of order $p^n$ for some integer $n \ge 0$. Let $M$ be a maximal subgroup of $G$, that is, a subgroup $M \ne G$ such that the only subgroups of $G$ containing $M$ are $M$ and $G$. Then $M$ is a normal subgroup of $G$ and its index $[G : M]$ is $p$. When $n = 0$ the group $G$ has no maximal subgroup and the statement is empty.

## Depends on

- [Subgroup](../../group-basics/subgroup.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Index of a subgroup](../../group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [A finite group is a p-group exactly when its order is a power of p](a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md), to see $G$ as a $p$-group in the sense of the next two pages
- [A finite p-group is nilpotent](a-finite-p-group-is-nilpotent.md)
- [In a nilpotent p-group the maximal subgroups are exactly the subgroups of index p](in-a-nilpotent-p-group-the-maximal-subgroups-are-the-subgroups-of-index-p.md), for $[G : M] = p$
- [A nontrivial finite p-group has nontrivial center](a-nontrivial-finite-p-group-has-nontrivial-center.md), for the normality of $M$ by induction on $n$: either $Z(G) \not\subseteq M$ and then $G = M\,Z(G)$ normalizes $M$, or $Z(G) \subseteq M$ and one passes to $G/Z(G)$
- [The product of a subgroup and a normal subgroup](../../group-basics/cosets-index-and-normality/product-with-normal-subgroup.md), for the subgroup $M\,Z(G)$
- [Correspondence theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md), for the maximal subgroup $M/Z(G)$ of $G/Z(G)$
- [The kernel of a homomorphism from a group is a normal subgroup](../../group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md), to lift the normality of $M/Z(G)$ to $M$

## Sources

- Keith Conrad, *Subgroup series II*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries2.pdf> (copy read 10 December 2026), proof of Theorem 3.11, p. 7, which states this for finite $p$-groups as a consequence of Theorem 2.2(2), p. 2, and of the nilpotence of finite $p$-groups (p. 1).
- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Appendix A (Additional Exercises), Exercise 57.
