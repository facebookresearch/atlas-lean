# Restricting a dependent function to a set

For a subset $S$ of a type and a function with value in a type depending on its argument, the domain restriction takes a member of $S$ to the original value at its underlying element.

## Idea

A family of vectors may have different dimensions at different indices. Restricting to the even indices does not force those dimensions to become equal.

## Statements

- [Definition of restricting a dependent function to a set (`Set.domRestrict`)](definition-of-restricting-a-dependent-function-t.md).

## In Mathlib

- [A restricted dependent function equals a given section exactly when their values agree at every point of the set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Restrict.lean#L45 "Set.domRestrict_eq_iff").
