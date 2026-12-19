# Pre-sets and the quotient model of ZFC

At universe level $u$, a pre-set consists of an index type in that universe and a family of child pre-sets indexed by it. The type of sets, in level $u+1$, is the quotient of pre-sets by extensional equivalence: every child on one side must have an equivalent child on the other, in both directions.

## Idea

An empty index type represents the empty set. Giving two indices the same empty child instead of using that child once changes the pre-set presentation, but not the singleton it represents.

## Statements

- [Sets as extensional equivalence classes of pre-sets (`ZFSet`)](sets-as-extensional-equivalence-classes-of-pre-s.md).

## In Mathlib

- [The indexing type and family of children of a pre-set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/PSet.lean#L42 "PSet").
- [The two child-matching conditions for extensional equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/PSet.lean#L63 "PSet.Equiv").
