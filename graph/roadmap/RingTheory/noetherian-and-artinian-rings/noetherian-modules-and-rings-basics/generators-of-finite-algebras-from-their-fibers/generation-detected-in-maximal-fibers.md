# Maximal fibers detect generation by a fixed tuple

Let $R$ be a commutative Noetherian ring with identity, and let $A$ be a finitely generated $R$-module with an $R$-bilinear product; no associativity, commutativity, or multiplicative identity is assumed. For a maximal ideal $\mathfrak m$, let $k(\mathfrak m)=R/\mathfrak m$ and $A(\mathfrak m)=A\otimes_R k(\mathfrak m)$, with product $(a\otimes u)(b\otimes v)=(ab)\otimes(uv)$. Over either coefficient ring, a tuple generates if the smallest submodule containing its entries and closed under multiplication is the entire algebra, without adjoining an identity.

For any integer $r\ge 0$ and tuple $(a_1,\ldots,a_r)$ in $A$, the tuple generates $A$ if and only if $(a_1\otimes 1,\ldots,a_r\otimes 1)$ generates $A(\mathfrak m)$ for every maximal ideal $\mathfrak m$ of $R$.

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)
- [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md)

## Proof depends on

- [Nakayama's lemma for maps onto a finite module](../../../local-rings/nakayama-surjectivity-criterion.md)

## Sources

- Uriya A. First and Zinovy Reichstein, "On the number of generators of an algebra", C. R. Math. Acad. Sci. Paris 355 (2017), no. 1, 5–9, doi:10.1016/j.crma.2016.11.015; arXiv:1610.08156v3, Lemma 2.1, p. 2.
