# Big Witt addition as multiplication of formal power series

For a commutative ring $A$ with identity let $W(A)$ use all positive integers as indices, and let $\Gamma(A)$ be the multiplicative group of series in $A[[t]]$ with constant coefficient $1$. There is a natural isomorphism of abelian groups

$$\gamma:(W(A),+)\longrightarrow\Gamma(A),\qquad (a_n)_{n\geq1}\longmapsto\prod_{n\geq1}(1-a_nt^n)^{-1}.$$

For $g=\gamma(a)$, its formal logarithmic derivative records the big ghost coordinates $w_n(a)$:

$$t\,g'(t)g(t)^{-1}=\sum_{n\geq1}w_n(a)t^n.$$

The operation on the series side of the isomorphism is ordinary multiplication; the operation on the Witt side is addition.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)

## Expansion

The required local inputs include big Witt ghost coordinates, coefficientwise formal products, and formal differentiation of a unit series.

## Related results

- [The big Witt ring determined by its ghost polynomials](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)

## Sources

- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (2010), §1, Proposition 1.14 and proof, pp. 12–13, including the commutative diagram.
