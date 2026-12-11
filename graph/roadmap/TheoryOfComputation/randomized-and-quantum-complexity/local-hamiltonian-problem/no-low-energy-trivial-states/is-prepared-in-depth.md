# State prepared in a given depth

A complex `2 ^ n × 2 ^ n` matrix `ρ` is prepared in
depth `d` when, for some number `a` of ancilla qubits, some list of at most `d` layers of
two-qubit gates on `n + a` qubits maps the all-zero state `|0⟩^{⊗(n+a)}` to a vector whose
reduced state on the `n` low-order qubits, the `a` ancilla qubits traced out, is `ρ`; that is,
`ρ = Tr_anc (U (|0⟩⟨0|^{⊗(n+a)}) U†)` for the product `U` of the gates. The gates are arbitrary
two-qubit unitaries and no geometric locality is assumed.
