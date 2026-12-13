# Building an extension from a two-cocycle

Let a group $Q$ act by automorphisms on an additive abelian group $A$, and let $c:Q\times Q\to A$ be a two-cocycle, not necessarily normalized. Put $u=-c(1,1)$. The set $A\times Q$ becomes a group $E_c$ with identity $(u,1)$ and multiplication

$$
(a,q)(b,r)=(a+q\cdot b+c(q,r),qr).
$$

The maps $a\mapsto(a+u,1)$ and $(a,q)\mapsto q$ give an extension of $Q$ by $A$ whose induced action on $A$ is the given one.

## Depends on

- [Group extension](../semidirect-products-and-split-extensions/group-extension.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Second cohomology as a quotient of two-cocycles](second-cohomology.md)
- [The quotient action on an abelian kernel](quotient-action.md)

## Sources

- C. Löh, [*Group Cohomology*](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), summer semester 2019, §1.5.2, proof of Theorem 1.5.10, “A group structure out of a cocycle”, “An extension out of a cocycle” and “The induced action on the kernel”, pp. 36–37.
