# Fraction pairs over a submonoid

Let $M$ be a commutative monoid, $G$ a commutative group, and $f:M\to G$ a localization at the whole of $M$. For a submonoid $T$ of $G$, the associated submonoid of $M\times M$ consists of the pairs $(a,b)$ for which $f(a)/f(b)$ belongs to $T$. Pairs multiply coordinate by coordinate, with identity $(1,1)$.

## Idea

The test on pairs need not be done in the original model of the completion: transport $T$ back along the canonical isomorphism from another model, and exactly the same pairs in $M\times M$ pass the test.

Sources:

- [Mathlib, `Submonoid.divPairs`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/DivPairs.lean#L32 "Submonoid.divPairs").
- [Mathlib, `Submonoid.divPairs_comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/DivPairs.lean#L39 "Submonoid.divPairs_comap").

## Statements

- [Pairs whose quotient lies in a given submonoid](pairs-whose-quotient-lies-in-a-given-submonoid.md)
- [Fraction pairs do not depend on the model of the completion](fraction-pairs-do-not-depend-on-the-model-of-the.md) — This shows that the fraction-pair construction selects the same pairs in $M\times M$ when the target submonoid is transported to another model of the completion.
