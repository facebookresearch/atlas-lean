# Tableau update for CNOT

For a control `c` and a target `t` with `c ≠ t` (`hct`) and every
tableau `T`, the state space of `T.map (PauliGroup.conjCnot c t)` is the image of
`T.stateSpace` under `Clifford.cnotAt c t`.
