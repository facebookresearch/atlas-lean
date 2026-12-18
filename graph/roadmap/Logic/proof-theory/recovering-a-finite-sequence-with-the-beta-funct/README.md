# Recovering a finite sequence with the beta function

For a finite list of natural numbers, take the code produced by the beta encoding of the list. At each natural index strictly smaller than the length, applying the beta function to that code and the index gives the entry at that index. This asserts nothing about decoding indices beyond the list.

## Idea

A single number can stand for the whole sequence. The encoder arranges simultaneous remainder conditions; the decoder reads one remainder at the requested position.

## Statements

- [Decoding the arithmetic code of a finite sequence](decoding-the-arithmetic-code-of-a-finite-sequenc.md) (`Nat.beta_unbeta_coe`).

## In Mathlib

- [The decoder takes a remainder using the two components of a paired natural number](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L91 "Nat.beta").
- [The encoder solves simultaneous congruences and pairs the solution with the modulus parameter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L95 "Nat.unbeta").
