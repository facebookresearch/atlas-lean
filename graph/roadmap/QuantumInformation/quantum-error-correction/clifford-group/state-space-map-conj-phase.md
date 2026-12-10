# Tableau update for `S`

For every qubit `j` and tableau `T`, the state space of
`T.map (PauliGroup.conjPhase j)` is the image of `T.stateSpace` under `Clifford.phaseAt j`.
