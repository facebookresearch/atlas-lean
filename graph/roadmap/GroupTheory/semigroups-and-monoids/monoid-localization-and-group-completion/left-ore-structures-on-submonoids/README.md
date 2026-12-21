# Left Ore structures on submonoids

Let $S$ be a submonoid of a monoid $R$. A left Ore structure on $S$ requires that whenever $as=bs$ with $a,b\in R$ and $s\in S$, some $u\in S$ satisfies $ua=ub$. It also chooses, for each $r\in R$ and $s\in S$, a numerator $v\in R$ and a denominator $t\in S$ satisfying $tr=vs$.

## Idea

In a commutative monoid one may take $t=s$ and $v=r$, since $sr=rs$. Left Ore data supply a replacement for this exchange when the order of the factors matters.

Sources:

- [Mathlib, `OreLocalization.OreSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OreLocalization/OreSet.lean#L50 "OreLocalization.OreSet").
- [Mathlib, `OreLocalization.oreSetComm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OreLocalization/OreSet.lean#L119 "OreLocalization.oreSetComm").

## Statements

- [Left Ore data for a submonoid](left-ore-data-for-a-submonoid.md)
- [Equality of left fractions for a monoid action](equality-of-left-fractions-for-a-monoid-action.md) — This shows how the Ore data are used to compare fractions: one left multiplier from $S$ and one from $R$ must make both numerators and both denominators agree.

## In Mathlib

- [Surjectivity of the denominator-one map for a finite Ore submonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OreLocalization/Cardinality.lean#L36 "OreLocalization.oreDiv_one_surjective_of_finite_left")
