# Element orders in a coset modulo an abelian normal subgroup

Let $A$ be an abelian normal subgroup of a finite group $G$ and let $g\in G$. Write $o(x)$ for the order of an element $x$, let $m=o(gA)$ in $G/A$, and suppose $\gcd(m,|A|)=1$. Put $C=C_A(g)=\{a\in A:ag=ga\}$.

The coset $gA$ contains an element $t$ of order $m$. For every such $t$, the map

$$
F_t\colon A\longrightarrow C,\qquad a\longmapsto (ta)^m
$$

is a surjective group homomorphism. Each $c\in C$ has exactly $|A|/|C|$ preimages, and for every $a\in A$,

$$
o(ta)=m\,o(F_t(a)).
$$

## Depends on

- [Abelian group](../../group-basics/abelian-group.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Quotient group](../../group-basics/quotient-group.md)
- [Order of an element](order-of-an-element.md)
- [Centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Group homomorphism](../../semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Powers in a coset as products of conjugates](powers-in-a-coset-as-products-of-conjugates.md), for the formula for $(ta)^m$
- [The norm map of a coprime automorphism of a finite abelian group](../../automorphisms/fixed-points-of-automorphisms/coprime-automorphism-groups/norm-map-of-a-coprime-automorphism.md), for the image and the fibres of $F_t$
- [Bijectivity of a coprime power map](coprime-power-map.md), for the element $t$
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md)
- [The order of the image of an element divides its order](order-of-the-image-of-an-element-divides-its-order.md)
- [The integer powers of a group element that equal the identity are the multiples of its order](../element-order-divides-exponent.md)

## Expansion

The two steps of the proof have pages, listed above: the powers in a coset as products of conjugates, and the norm map of an automorphism of $A$. Look for the statement in a textbook on finite groups.

## Sources

- For the conventions on element orders and centralizers only: the mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `orderOf` in `Mathlib.GroupTheory.OrderOfElement` (lines 174–180) and `Subgroup.centralizer` in `Mathlib.GroupTheory.Subgroup.Centralizer` (lines 28–37). The coset result is derived here.
