# Partial recursive functions

For partial functions on natural numbers, the partial recursive functions form the least class containing zero, successor and both projections of the fixed natural-number pairing. The class is closed under pairing outputs, composition, primitive recursion with a parameter, and minimisation. In primitive recursion the base function supplies the value at zero and the step function receives the parameter, the previous index and the previous value, encoded as $\langle a,\langle j,v\rangle\rangle$ for parameter $a$, index $j$ and value $v$. In minimisation, on parameter $a$ one seeks the least $n$ for which the given partial function on the pair $(a,n)$ returns zero; every earlier trial must be defined and nonzero. Operations needing an undefined intermediate value are themselves undefined.

## Idea

A search can run forever even though each individual trial is an effective computation. That is why the class is formulated for functions that need not return a value on every input.

## Statements

- [Unary partial recursive functions](closure-under-effective-operations-and-search.md) (`Nat.Partrec`)

## In Mathlib

- [`Nat.Partrec'.part_iff₁`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecBasis.lean#L151 "Nat.Partrec'.part_iff₁") — The alternative finite-arity basis gives the same unary partial recursive functions (`Mathlib/Computability/PartrecBasis`).
