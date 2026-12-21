# Functions of several variables

For a natural number $n$, an ordered family of $n$ input types and a result type in the same universe, the curried function type is defined recursively. With no inputs it is the result type. Otherwise it is the function type from the first input type to the curried type for the remaining inputs.

## Idea

Application consumes one argument at a time; the residual value can itself still be a function. [Finitary operations](../finitary-operation.md) specialise this construction to one common type for the inputs and output.

## Statements

- [Definition of functions of several variables (`Function.FromTypes`)](definition-of-functions-of-several-variables.md).

## In Mathlib

- [The successor-arity rule when every argument has the same type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/OfArity.lean#L37 "Function.ofArity_succ").
