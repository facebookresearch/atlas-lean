# Truth of a polyadic counting formula

Evaluate a formula on the carrier `Fin n`, with
`P p` interpreting the unary symbol `p` and `ρ` assigning the variable indices. `bot` is false;
`pred p i` holds when `P p (ρ i)`; `equal i j` holds when `ρ i = ρ j`; `neg` and `conj` are
negation and conjunction. `ex φ` holds when `φ` holds for some element `x` of the carrier at
index 0, with outer index `j` at `j + 1`. `ge k φ m ψ` holds when the number of tuples
`u : Fin k → Fin n` for which `φ` holds under `prepend u ρ` is at least the number of tuples
`v : Fin m → Fin n` for which `ψ` holds under `prepend v ρ`; both counts range over all ordered
tuples, repeated entries included (`tupleCount`).
