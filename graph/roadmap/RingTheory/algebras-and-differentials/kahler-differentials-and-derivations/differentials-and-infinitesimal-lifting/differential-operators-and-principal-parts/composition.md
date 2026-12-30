# Order bound for a composition of differential operators

Let $L,M,N$ be modules over a commutative $A$-algebra $B$, with $A$ commutative and the structure map unital. Suppose $D:L\to M$ has order at most $p$ relative to $A$ and $E:M\to N$ has order at most $q$ relative to $A$, where $p,q\geq0$. Then $E\circ D:L\to N$ has order at most $p+q$ relative to $A$. This is an upper bound, not an equality of least orders.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Order of a differential operator between modules](order.md)

## Proof depends on

- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [Principal parts represent differential operators of bounded order](representation.md)
- [A vanishing power of a sum of commuting elements](../../../../commutative-rings/ideals-and-ideal-operations/vanishing-power-of-a-sum-of-commuting-elements.md)

## Expansion

- The map $P^{p+q}_{B/A}\to P^q_{B/A}\otimes_B P^p_{B/A}$ with the right $B$-action on the first algebra and the left $B$-action on the second.
- The induced map $P^{p+q}_{B/A}(L)\to P^q_{B/A}(P^p_{B/A}(L))$ and its value on universal elements.

## Related results

- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Product Map ker pow eq bot](../../../augmented-weil-algebras/augmentation/product-map-ker-pow-eq-bot.md)

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), Proposition 16.8.9, pp. 43–45, in its affine module case; the proof uses Lemma 16.8.9.1.
- H. Brenner, J. Jeffries and L. Núñez-Betancourt, [*Quantifying singularities with differential operators*](https://arxiv.org/pdf/1810.04476v1), arXiv:1810.04476v1, paragraph following Definition 2.2, p. 6, for the multiplicative filtration on operators from the ring to itself.
