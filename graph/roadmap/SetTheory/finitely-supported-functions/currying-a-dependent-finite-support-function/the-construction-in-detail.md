# Currying a dependent finite-support function

Given types indexed by dependent pairs $(i,j)$, with a zero in each value type and decidable equality of outer indices, a finitely supported section on those pairs gives a finitely supported outer section of finitely supported inner sections. At $i$ and then $j$ its value is the original value at $(i,j)$.

## Sources

- Mathlib, [`DFinsupp.sigmaCurry`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/DFinsupp/Sigma.lean#L44 "DFinsupp.sigmaCurry").
