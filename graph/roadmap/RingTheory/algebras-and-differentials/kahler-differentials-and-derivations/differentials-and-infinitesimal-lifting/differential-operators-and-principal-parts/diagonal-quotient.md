# The diagonal quotient defining principal parts

Let $A\to B$ be a map of commutative rings with identity, $M$ a $B$-module, and $n\geq0$. Write $J$ for the kernel of multiplication $B\otimes_A B\to B$. The module of **principal parts of order $n$** of $M$ is

$$P^n_{B/A}(M)=(B\otimes_A M)\big/J^{n+1}(B\otimes_A M).$$

Here $(u\otimes v)(b\otimes x)=ub\otimes vx$. The displayed quotient is viewed as a $B$-module using $b\mapsto b\otimes1$. Its canonical map from $M$ sends $x$ to the class of $1\otimes x$; denote this map by $j^n_M$.

## Depends on

- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

None; this is a definition.

## Expansion

In the field setup $A=K$ and $B=R$, the [residue-field diagonal ideal](residue-field-diagonal-ideal.md) is the extension of the multiplication kernel $J$ along $R\otimes_K R\to F\otimes_K R_{\mathfrak p}$, where $F$ is the residue field at $\mathfrak p$. When $F/K$ is separable algebraic, [its power quotients agree with the localized prime-power quotients](residue-field-diagonal-quotients.md). The general construction still needs separate treatments of the powers $J^{n+1}$ and of the submodule $J^{n+1}(B\otimes_A M)$ obtained by their action.

## Related results

- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), §§16.7.2, 16.7.4–5 and 16.8.2, pp. 37–38 and 40, for the two actions, the universal map and its affine quotient model.
- Y. Cid-Ruiz and B. Sturmfels, [*Primary Decomposition with Differential Operators*](https://arxiv.org/pdf/2101.03643v1), arXiv:2101.03643v1, Setup 2.1 and Definition 2.4 with the following paragraph, p. 3, for algebras essentially of finite type in the stated field setup.
