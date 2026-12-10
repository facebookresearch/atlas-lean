# Conjugation rule for `H`

For every qubit `j` and `P : PauliGroup n`,
`toMatrix (conjHadamard j P) = H_j (toMatrix P) H_j*` with `H_j = Clifford.hadamardAt j`.
