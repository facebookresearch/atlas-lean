# Boolean values exhaust the Boolean type

The whole set of Boolean values is the two-element set consisting of false and true.

## Idea

For a function on Booleans there are only two inputs to inspect. For example, its image contains exactly the values it takes at false and at true.

## Statements

- [The full set of Boolean values](the-full-set-of-boolean-values.md) (`Bool.univ_eq`).

## In Mathlib

- [The image of a function with Boolean domain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Bool/Set.lean#L30 "Bool.range_eq").
- [True and false are distinct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Bool/Basic.lean#L32 "Bool.true_eq_false_eq_False").
- [Testing a decidable predicate on every entry of a list by a Boolean fold](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Bool/AllAny.lean#L27 "List.all_iff_forall_prop").
