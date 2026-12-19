# Completeness of `decideUniversalWith` over `(ℕ × ℕ, =₁, =)`:

For finite label and state
types `S` and `Q` with decidable equality and a universal unambiguous `r`-register automaton
description `D`, `decideUniversalWith D M = true` holds whenever
`nestedUniversalBoundNum (Fintype.card Q) r ≤ M`.
