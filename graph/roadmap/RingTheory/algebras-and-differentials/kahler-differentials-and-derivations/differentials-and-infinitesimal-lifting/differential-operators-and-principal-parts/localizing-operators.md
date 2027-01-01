# Localizing operators between modules over an essentially finite type algebra

Let $k$ be a field, $B$ a commutative $k$-algebra essentially of finite type, and $A\subseteq B$ a $k$-subalgebra over which $B$ is also essentially of finite type. Let $M,N$ be $B$-modules with $M$ finitely generated. For a multiplicatively closed set $W\subset B$, put $S=W^{-1}B$ and $A'=(W\cap A)^{-1}A$. Localization gives an isomorphism

$$S\otimes_B\operatorname{Diff}_{B/A}(M,N)\;\simeq\;\operatorname{Diff}_{S/A'}(W^{-1}M,W^{-1}N),$$

where $\operatorname{Diff}$ is the union over finite order bounds. No finite-generation assumption on $N$ is imposed.

## Depends on


- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Finitely generated algebra](../../../generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [Order of a differential operator between modules](order.md)
- [Algebra essentially of finite type](../../../generators-and-presentations-of-algebras/algebras-essentially-of-finite-type/localization-of-a-finite-type-subalgebra.md)

## Proof depends on


- [Order of a differential operator between modules](order.md)
- [Localizing the algebra of principal parts](localization.md)
- [Principal parts represent differential operators of bounded order](representation.md)
- [Localization of the module of principal parts](localizing-module-principal-parts.md)

## Expansion

For each base ring $C=k$ or $C=A$, Mathlib’s `Algebra.EssFiniteType C B` means that for some finite set $U\subseteq B$, the algebra $B$ is the localization of $C[U]$ at the preimage of the units of $B$ under $C[U]\hookrightarrow B$. The localization isomorphism for the representing modules is supplied by the module principal-parts result. It remains to prove that $P^n_{B/A}(M)$ is finitely presented as a left $B$-module for each integer $n\ge 0$ under the stated hypotheses, without assuming $A$ is Noetherian, and to establish the canonical comparison from $W^{-1}\operatorname{Hom}_B(P^n_{B/A}(M),N)$ to $\operatorname{Hom}_S(W^{-1}P^n_{B/A}(M),W^{-1}N)$ for arbitrary $N$. The fixed-order comparisons must be compatible with increasing the order bound to give the claimed isomorphism on the union.

## Related results

- [Linear maps out of an extension of scalars](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md)

## Sources

- Y. Cid-Ruiz and B. Sturmfels, [*Primary Decomposition with Differential Operators*](https://arxiv.org/pdf/2101.03643v1), arXiv:2101.03643v1, Setup 2.1, Definition 2.2 and Lemma 2.6(i), pp. 3–4, for the union over all orders and a finitely generated source module.
- Mathlib, `Algebra.EssFiniteType`, `Mathlib/RingTheory/EssentialFiniteness.lean`, lines 39–41.
- Y. Cid-Ruiz, [*Noetherian operators, primary submodules and symbolic powers*](https://arxiv.org/pdf/1909.07253v2), arXiv:1909.07253v2, Lemma 2.7(iv) and proof, pp. 6–7, for a fixed order when that module of principal parts is finitely presented.
