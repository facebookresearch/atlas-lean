# Big Witt addition as multiplication of formal power series

For a commutative ring $A$ with identity let $W(A)$ use all positive integers as indices, and let $\Gamma(A)$ be the multiplicative group of series in $A[[t]]$ with constant coefficient $1$. There is a natural isomorphism of abelian groups

$$\gamma:(W(A),+)\longrightarrow\Gamma(A),\qquad (a_n)_{n\geq1}\longmapsto\prod_{n\geq1}(1-a_nt^n)^{-1}.$$

For $g=\gamma(a)$, its formal logarithmic derivative records the big ghost coordinates $w_n(a)$:

$$t\,g'(t)g(t)^{-1}=\sum_{n\geq1}w_n(a)t^n.$$

The operation on the series side of the isomorphism is ordinary multiplication; the operation on the Witt side is addition.

## Depends on


- [Units of the power series ring](../../../formal-power-series/units-order-and-completion/unit-criterion.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- [The big Witt ring determined by its ghost polynomials](../binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)
- [Coefficientwise product of inverse Witt factors](coefficientwise-witt-product.md)
- [Scaled formal logarithmic derivative of a unit series](scaled-formal-logarithmic-derivative.md)

## Proof depends on


- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Unique factorization into inverse Witt factors](unique-witt-factorization.md)
- [The formal logarithmic derivative sends products to sums](formal-log-derivative-product-rule.md)

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), no. 1, 135–207, DOI `10.1007/s11511-015-0124-y`. Locators in [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3): §1, Proposition 1.14 and its proof, pp. 14–15, including the commutative diagram.
