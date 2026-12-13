# Tableau update for `H`

For every qubit `j` and tableau `T`, the state space of
`T.map (PauliGroup.conjHadamard j)` is the image of `T.stateSpace` under
`Clifford.hadamardAt j`.
