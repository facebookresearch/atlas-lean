# The big Witt ring on an arbitrary truncation set

Fix a truncation set $S$, which may be empty or infinite. For each commutative ring with identity $A$, let $A^S$ be the set of families $(a_n)_{n\in S}$ with entries in $A$. There is a unique assignment of a commutative unital ring structure $W_S(A)$ to this set for every $A$ such that applying unital ring homomorphisms coordinatewise makes $W_S$ a functor and the ghost maps

$$w_A:W_S(A)\longrightarrow A^S,\qquad w_A((a_d)_{d\in S})=\left(\sum_{d\mid n}d\,a_d^{n/d}\right)_{n\in S}$$

form a natural transformation to the product-ring functor. The sum ranges over the positive divisors of $n$. The target $A^S$ has coordinatewise ring operations, and the product-ring functor acts coordinatewise on homomorphisms. For $S=\varnothing$, the product is the one-element ring.

## Depends on

- [Truncation sets for big Witt vectors](witt-truncation-set.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [Dwork’s criterion for big Witt ghost coordinates](dwork-ghost-image.md)

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* 214 (2015), no. 1, 135–207, DOI 10.1007/s11511-015-0124-y; arXiv:1006.3125v3, §1, ghost-map formula on p. 6 and Proposition 1.2 on p. 7.
