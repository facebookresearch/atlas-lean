# Deterministic local one-tape machines

A finite alphabet `Fin (extraSymbols + 3)` and
finitely many states `Fin (extraStates + 3)`; the transition reads the state and the scanned
symbol and returns the next state, the symbol to write and a head move (left, stay or right).
State `0` is initial, `1` accepts and `2` rejects; symbol `0` is the blank and symbols `1` and
`2` encode the input bits `false` and `true`.
