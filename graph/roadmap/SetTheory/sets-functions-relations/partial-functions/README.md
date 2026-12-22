# Partial functions

A partial function from $A$ to $B$ is a function assigning to each element of $A$ a partial element of $B$. A partial element is a proposition specifying definedness together with a function taking a proof of that proposition to a value in $B$.

## Idea

Definedness may depend on the argument. It need not be decidable, so the representation does not require a test that detects missing values.

## Statements

- [Definition of partial functions (`PFun`)](definition-of-partial-functions.md).

## In Mathlib

- [The proposition and value function making up a partial element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Part.lean#L58 "Part").
