# Lifting an equivalence to optional values

An equivalence from $A$ to $B$ gives an equivalence between their types of optional values. Its forward map fixes the absent value and applies the given equivalence to a present value; its inverse uses the inverse equivalence in the same way.

## Sources

- Mathlib, [`Equiv.optionCongr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Option.lean#L36 "Equiv.optionCongr").
