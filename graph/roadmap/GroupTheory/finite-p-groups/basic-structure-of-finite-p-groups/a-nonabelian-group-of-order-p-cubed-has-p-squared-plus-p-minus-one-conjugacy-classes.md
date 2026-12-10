# A nonabelian group of order p³ has p² + p − 1 conjugacy classes

Let $p$ be a prime and let $G$ be a nonabelian group of order $p^3$. Then $G$ has exactly $p^2 + p - 1$ conjugacy classes: $p$ of them have one element and the other $p^2 - 1$ have $p$ elements. This includes $p = 2$.

## Depends on

- [Abelian group](../../group-basics/abelian-group.md), for the nonabelian condition
- [Conjugacy class](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md)

## Proof depends on

- [Center and commutator subgroup of a nonabelian group of order p³](center-and-commutator-subgroup-of-a-nonabelian-group-of-order-p-cubed.md), for $|Z(G)| = p$
- [Center of a group](../../group-basics/group-center.md), since the classes with one element are those of the central elements
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md), since for $g \notin Z(G)$ the centralizer of $g$ contains $Z(G)$ and $g$ and is a proper subgroup, hence has order $p^2$
- [Class size times centralizer order](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class-card-mul-centralizer-card.md), so that each class outside $Z(G)$ has $p$ elements
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the order of the centralizer

## Sources

- Keith Conrad, *Groups of order $p^3$*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/groupsp3.pdf> (copy read 10 December 2026), Remark 3.3, pp. 4–5.
