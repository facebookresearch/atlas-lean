# A presentation of the pushout of two group homomorphisms

Let $\alpha_i:A\to G_i$ be group homomorphisms for $i=1,2$. Take one generator $x_{i,g}$ for each $g\in G_i$, keeping the two sets of generators disjoint. Impose the relations

$$
x_{i,g}x_{i,h}=x_{i,gh}\quad (g,h\in G_i),\qquad
x_{1,\alpha_1(a)}=x_{2,\alpha_2(a)}\quad (a\in A).
$$

The group so presented, with the maps $g\mapsto x_{i,g}$ from the two factors, is a pushout of the given homomorphisms. Every other pushout is isomorphic to it by a unique isomorphism respecting both factor maps.

## Expansion

Statement prerequisites:

- [Amalgamated free product (pushout of groups)](../../../../free-groups/free-products/amalgamated-free-product.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../semigroups-and-monoids/group-homomorphism.md)
- [Group given by generators and relations](../presented-group.md)
- [Isomorphism of groups](../../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

Proof prerequisites:

- [Homomorphisms out of a presented group (von Dyck's theorem)](../universal-property-of-presented-groups.md)

## Sources

- Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Universität Regensburg, version of July 29, 2022, §1.3.2, Definition 1.3.6 and Theorem 1.3.9 with its construction, pp. 33–35.
