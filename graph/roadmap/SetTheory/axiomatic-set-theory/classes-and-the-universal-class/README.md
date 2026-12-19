# Classes and the universal class

A class in a fixed ZFC universe is a subset of the type of all sets of that universe. Its membership predicate takes such a set as input. The universal class is the full subset, with membership true for every set.

## Idea

Quantifying over all sets defines a class without producing a set that has exactly those members. This distinction permits a universal class without a universal set.

## Statements

- [Classes as subsets of the type of sets (`ZFClass`)](classes-as-subsets-of-the-type-of-sets.md).

## In Mathlib

- [Class membership requires the prospective member to be represented by a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Class.lean#L37 "ZFClass.CMem").
- [The universal class is not a class member of itself](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Class.lean#L71 "ZFClass.univ_notCMem_univ").
