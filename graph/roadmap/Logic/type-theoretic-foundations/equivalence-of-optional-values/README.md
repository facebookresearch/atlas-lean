# Equivalence of optional values

An equivalence from $A$ to $B$ gives an equivalence between their types of optional values. Its forward map fixes the absent value and applies the given equivalence to a present value; its inverse uses the inverse equivalence in the same way.

## Idea

The extra value has no partner in either original type. Matching absence with absence leaves precisely the old bijection to handle the present cases.

## Statements

- [Lifting an equivalence to optional values](lifting-an-equivalence-to-optional-values.md) (`Equiv.optionCongr`).

## In Mathlib

- [Defining a function separately on absence and presence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Option/Defs.lean#L33 "Option.elim'").
