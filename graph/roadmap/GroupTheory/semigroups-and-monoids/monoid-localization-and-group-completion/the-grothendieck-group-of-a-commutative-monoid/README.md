# The Grothendieck group of a commutative monoid

The Grothendieck group of a commutative monoid $M$ is its localization with the whole of $M$ as denominator submonoid. Its elements are formal fractions $a/b$ with both $a$ and $b$ in $M$. Two such fractions $a/b$ and $c/d$ are equal exactly when $tad=tbc$ for some $t\in M$. The product is $(ac)/(bd)$, the identity is $1/1$, and the inverse of $a/b$ is $b/a$.

## Idea

Group completion lets one use a group as the domain without choosing new images for the fractions: a homomorphism from $M$ to a commutative group extends uniquely to its completion.

Sources:

- [Mathlib, `Algebra.GrothendieckGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/GrothendieckGroup.lean#L36 "Algebra.GrothendieckGroup").
- [Mathlib, `Localization.r_iff_exists`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L191 "Localization.r_iff_exists").
- [Mathlib, `Localization.mk_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L252 "Localization.mk_mul").
- [Mathlib, `Localization.mk_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L257 "Localization.mk_one").
- [Mathlib, `Algebra.GrothendieckGroup.inv_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/GrothendieckGroup.lean#L59 "Algebra.GrothendieckGroup.inv_mk").
- [Mathlib, `Algebra.GrothendieckGroup.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/GrothendieckGroup.lean#L81 "Algebra.GrothendieckGroup.lift").
- [Mathlib, `Localization.mk_eq_mk_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L224 "Localization.mk_eq_mk_iff").

## Statements

- [The group completion by formal fractions](the-group-completion-by-formal-fractions.md)
- [Embedding a cancellative monoid in its completion](embedding-a-cancellative-monoid-in-its-completio.md) — This specializes the completion construction to cancellative monoids, where distinct elements remain distinct under $a\mapsto a/1$.
