# Decoding the arithmetic code of a finite sequence

For a finite list of natural numbers, take the code produced by the beta encoding of the list. At each natural index strictly smaller than the length, applying the beta function to that code and the index gives the entry at that index. This asserts nothing about decoding indices beyond the list.

## Sources

- Mathlib, [`Nat.beta_unbeta_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L102 "Nat.beta_unbeta_coe").
