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

- [Lagrange's theorem](../../group-basics/lagrange-theorem.md)
- [Bijectivity of a coprime power map](coprime-power-map.md)
- [Conjugation automorphisms](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)
- [Powers equal to the identity](../element-order-divides-exponent.md)
- [A left coset is in bijection with its subgroup](../../group-basics/coset-spaces-and-quotient-groups/the-inversion-bijection-for-left-and-right-coset/a-left-coset-is-in-bijection-with-its-subgroup.md)

## Expansion

The product-of-conjugates formula for $(ta)^m$ and the image of the norm $a\mapsto\prod_{i=0}^{m-1}\alpha^i(a)$ for an automorphism $\alpha$ of $A$ with $\alpha^m=1$ and $\gcd(m,|A|)=1$.

## Sources

- For the conventions on element orders and centralizers only: the mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `orderOf` in `Mathlib.GroupTheory.OrderOfElement` (lines 174–180) and `Subgroup.centralizer` in `Mathlib.GroupTheory.Subgroup.Centralizer` (lines 28–37). The coset result is derived here.
