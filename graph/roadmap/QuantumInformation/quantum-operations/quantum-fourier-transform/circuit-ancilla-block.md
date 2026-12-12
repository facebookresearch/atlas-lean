# Data-register block with clean ancillas

The block `(⟨0^a| ⊗ I) C (|0^a⟩ ⊗ I)` (the
ancilla factor first, as in `ancillaBlock`) of the matrix `C` of the gate list `gs` on
`n + a` qubits, the ancillas on the `a` high-order qubits (`qubitAncillaEquiv`): its `(y, x)`
entry is the entry of `C` between the basis states `x` and `y` of the data register with every
ancilla `0`.
