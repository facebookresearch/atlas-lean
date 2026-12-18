# Fraction pairs over a submonoid

Let $M$ be a commutative monoid, $G$ a commutative group, and $f:M\to G$ a localization at the whole of $M$. For a submonoid $T$ of $G$, the associated submonoid of $M\times M$ consists of the pairs $(a,b)$ for which $f(a)/f(b)$ belongs to $T$. Pairs multiply coordinate by coordinate, with identity $(1,1)$.

## Idea

Here membership is tested in the group, but the object being defined is a submonoid of pairs in the original monoid.

Source: [Mathlib, `Submonoid.divPairs`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/DivPairs.lean#L32 "Submonoid.divPairs").

## Statements

- [Pairs whose quotient lies in a given submonoid](pairs-whose-quotient-lies-in-a-given-submonoid.md)
- [Fraction pairs do not depend on the model of the completion](fraction-pairs-do-not-depend-on-the-model-of-the.md)
