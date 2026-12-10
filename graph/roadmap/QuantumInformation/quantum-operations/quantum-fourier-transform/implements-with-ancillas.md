# Exact implementation with clean ancillas, up to a global phase

The gate list `gs` on
`n + a` qubits implements the `n`-qubit matrix `U` up to the global phase `z` with `a` clean
ancillas when every gate is well-formed, `‖z‖ = 1`, and for every vector `φ` on the `n`
low-order (data) qubits, applying `gs` to `φ ⊗ |0^a⟩` gives `z (U φ) ⊗ |0^a⟩`: the ancillas,
the `a` high-order qubits, start and end in `|0⟩`.
