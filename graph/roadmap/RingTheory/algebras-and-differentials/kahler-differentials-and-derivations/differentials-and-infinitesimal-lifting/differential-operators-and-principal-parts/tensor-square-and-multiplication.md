# Base change of the tensor square and its multiplication map

Let $A$ be a commutative ring with identity and $B,A'$ commutative unital $A$-algebras. Set $B'=B\otimes_A A'$, $D=B\otimes_A B$ and $D'=B'\otimes_{A'} B'$. Write $\mu:D\to B$ and $\mu':D'\to B'$ for multiplication.

There is an $A'$-algebra isomorphism

$$
\begin{aligned}
\Phi:D\otimes_A A'&\longrightarrow D',\\
(b\otimes c)\otimes a'&\longmapsto (b\otimes 1)\otimes(c\otimes a').
\end{aligned}
$$

It identifies the base change of the diagonal with the diagonal of the new algebra: $\mu'\circ\Phi=\mu\otimes_A\mathrm{id}_{A'}$ as maps to $B'$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [A map from a tensor product of algebras with commuting images](../../../tensor-products-and-base-change-of-algebras/pushouts-of-algebras/tensor-product-map-from-commuting-algebra-maps.md)
- [Reassociating a tensor product of three modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/associativity.md)
- [Interchanging the two factors of a tensor product](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md)

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique I. Le langage des schémas*](https://www.numdam.org/item/PMIHES_1960__4__5_0.pdf), Publications Mathématiques de l’IHÉS 4 (1960), Proposition 3.2.2 and Corollary 3.2.3, p. 105, for affine products and their maps; Corollary 3.3.10 and (3.3.10.1), p. 110, for base change of the product and of the pair of identity maps.
- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), §16.3.7, p. 15, for the affine diagonal, and the proof of Proposition 16.4.5, p. 19, for this identification of products.
