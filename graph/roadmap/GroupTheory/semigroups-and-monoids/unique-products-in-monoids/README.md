# Unique products in monoids

Let $M$ be a set with multiplication. It has the unique product property when for every two nonempty finite subsets $A,B\subseteq M$ there are $a_0\in A$ and $b_0\in B$ such that $ab=a_0b_0$ with $a\in A$, $b\in B$ forces $a=a_0$ and $b=b_0$. Neither associativity nor a unit is needed in this definition.

## Idea

Uniqueness concerns one product for each choice of the two finite sets. It need not hold for all their products.

Sources:

- [Mathlib, `UniqueProds`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/UniqueProds/Basic.lean#L231 "UniqueProds").
- [Mathlib, `FreeMonoid.instTwoUniqueProds`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeMonoid/UniqueProds.lean#L26 "FreeMonoid.instTwoUniqueProds").
- [Mathlib, `TwoUniqueProds.toUniqueProds`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/UniqueProds/Basic.lean#L270 "TwoUniqueProds.toUniqueProds").

## Statements

- [Unique representation in a product of finite sets](unique-representation-in-a-product-of-finite-sets.md)
- [Two uniquely represented concatenations of words](two-uniquely-represented-concatenations-of-words.md) — Free monoids satisfy the stronger two-pair condition, which implies the unique product property.
