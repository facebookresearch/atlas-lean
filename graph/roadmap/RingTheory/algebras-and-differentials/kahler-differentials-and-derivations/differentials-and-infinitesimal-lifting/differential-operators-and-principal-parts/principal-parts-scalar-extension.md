# Arbitrary base change of the algebra of principal parts

Let $A$ be a commutative ring with identity and $B,A'$ commutative unital $A$-algebras. Put $B'=B\otimes_A A'$. For each integer $n\ge 0$ the canonical comparison

$$
\begin{aligned}
P^n_{B/A}(B)\otimes_A A'&\longrightarrow P^n_{B'/A'}(B'),\\
[b\otimes c]\otimes a'&\longmapsto [(b\otimes 1)\otimes(c\otimes a')]
\end{aligned}
$$

is an isomorphism of $B'$-algebras. The brackets on either side denote reduction modulo the $(n+1)$st power of the corresponding multiplication kernel. On the left $B$ acts through the first copy of $B$ and $A'$ acts on the scalar factor. On the right $B'$ acts through its first copy.

The result concerns the algebra itself and requires no flatness of $A'$ over $A$.

## Depends on

- [Commutative rings with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Modules](../../../../../Algebra/modules/module.md)
- [Universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [The map on principal parts from a commutative square of rings](principal-parts-ring-square.md)

## Proof depends on

- For a $B$-algebra $E$, transitivity of scalar extension identifies $E\otimes_B (B\otimes_A A')$ with $E\otimes_A A'$.
- [Base change of the tensor square and its multiplication map](tensor-square-and-multiplication.md)
- [The diagonal ideal after extension of scalars](extended-diagonal-ideal.md)
- [Interchanging tensor factors](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md) via `Algebra.TensorProduct.comm`, to put $A'$ on the left.
- [Tensoring with a quotient and affine infinitesimal neighbourhoods](affine-infinitesimal-neighbourhood.md) via `Algebra.TensorProduct.tensorQuotientEquiv` with $D=B\otimes_A B$, $J=\ker(D\to B)$ and quotient ideal $J^{n+1}$ in $D$. The pure-tensor formula uses `Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul`.
- [Extension of an ideal power](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-of-ideal-powers.md) via `Ideal.map_pow`, for $J^{n+1}D'=(JD')^{n+1}$ in $D'=B'\otimes_{A'}B'$.

## Related results

- [Linear maps out of an extension of scalars](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md)

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Algebra.TensorProduct.tensorQuotientEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Quotient.lean#L96 "Algebra.TensorProduct.tensorQuotientEquiv"), [`Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Quotient.lean#L113 "Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul") and [`Ideal.map_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L675 "Ideal.map_pow") for the quotient comparison at order $n$.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Algebra.TensorProduct.comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Maps.lean#L373 "Algebra.TensorProduct.comm") and [`Algebra.TensorProduct.comm_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Maps.lean#L381 "Algebra.TensorProduct.comm_tmul") for the algebra isomorphism interchanging the factors and its action on pure tensors.
- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), §16.3.7, p. 15, for the affine formula and scalar convention; §16.4.4 and Proposition 16.4.5, pp. 18–19, for the map and its bijectivity. The flatness hypothesis in Corollary 16.4.6, p. 19, concerns associated graded pieces.
- A. Grothendieck, [*Éléments de géométrie algébrique I. Le langage des schémas*](https://www.numdam.org/item/PMIHES_1960__4__5_0.pdf), Publications Mathématiques de l’IHÉS 4 (1960), Proposition 3.3.9, pp. 109–110, for transitivity of base change, and Corollary 3.3.10, p. 110, for the two tensor factors.
