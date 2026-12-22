# Equivalence of optional values

An equivalence from $A$ to $B$ gives an equivalence between their types of optional values. Its forward map fixes the absent value and applies the given equivalence to a present value; its inverse uses the inverse equivalence in the same way.

## Idea

The extra value has no partner in either original type. Matching absence with absence leaves precisely the old bijection to handle the present cases.

## Statements

- [Lifting an equivalence to optional values](lifting-an-equivalence-to-optional-values.md) (`Equiv.optionCongr`).
