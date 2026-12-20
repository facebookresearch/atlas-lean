# Definition of functions of several variables

For a natural number $n$, an ordered family of $n$ input types and a result type in the same universe, the curried function type is defined recursively. With no inputs it is the result type. Otherwise it is the function type from the first input type to the curried type for the remaining inputs.

## Sources

- Mathlib, [`Function.FromTypes`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/FromTypes.lean#L30 "Function.FromTypes").
