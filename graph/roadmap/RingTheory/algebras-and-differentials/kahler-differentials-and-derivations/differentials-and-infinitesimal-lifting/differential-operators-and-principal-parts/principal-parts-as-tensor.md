# Module principal parts as a tensor product

Let $A$ be a commutative ring with identity, let $R$ be a commutative $A$-algebra with a unital structure map, let $M$ be an $R$-module, and let $n\ge 0$ be an integer. Let $\Delta$ be the kernel of multiplication $R\otimes_A R\to R$. Write $P^n_{R/A}=(R\otimes_A R)/\Delta^{n+1}$ and $P^n_{R/A}(M)=(R\otimes_A M)/\Delta^{n+1}(R\otimes_A M)$, where $(a\otimes_A b)(r\otimes_A m)=ar\otimes_A bm$ for all $a,b,r\in R$ and $m\in M$. Use the second copy of $R$ to form the tensor product $P^n_{R/A}\otimes_R M$. The map determined for all $r,s\in R$ and $m\in M$ by

$$P^n_{R/A}\otimes_R M\longrightarrow P^n_{R/A}(M),\qquad [r\otimes_A s]\otimes_R m\longmapsto [r\otimes_A sm]$$

is an isomorphism of $R\otimes_A R$-modules, with the action on the source induced by multiplication on $P^n_{R/A}$ and brackets denoting quotient classes.

## Depends on

- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

None.

## Sources

- Y. Cid-Ruiz, Noetherian operators, primary submodules and symbolic powers, arXiv:1909.07253v2 (2020), Definition 2.4 and Remark 2.5, p. 5.
