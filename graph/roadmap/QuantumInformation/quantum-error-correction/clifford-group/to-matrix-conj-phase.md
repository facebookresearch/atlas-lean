# Conjugation rule for `S`

For every qubit `j` and `P : PauliGroup n`,
`toMatrix (conjPhase j P) = S_j (toMatrix P) S_j*` with `S_j = Clifford.phaseAt j`.
