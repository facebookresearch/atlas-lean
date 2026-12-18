# Closure under effective operations and search

For partial functions on natural numbers, the partial recursive functions form the least class containing zero, successor and both projections of the fixed natural-number pairing. The class is closed under pairing outputs, composition, primitive recursion with a parameter, and minimisation. In primitive recursion the base function supplies the value at zero and the step function receives the parameter, the previous index and the previous value, encoded by pairing. In minimisation, on parameter $a$ one seeks the least $n$ for which the given partial function on the pair $(a,n)$ returns zero; every earlier trial must be defined and nonzero. Operations needing an undefined intermediate value are themselves undefined.

Source: Mathlib, [`Nat.Partrec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Partrec.lean#L157 "Nat.Partrec").
