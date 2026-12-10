# The Hadamard gate is exact up to the global phase `e^{iπ/4}`

For distinct qubits
`p, q < N`, the exact Atlas gate `embeddedGate omegaH p q`, which applies
`((1 + i)/2) [[1, 1], [1, -1]]` to qubit `p` with `q` as spectator, has matrix
`e^{iπ/4} • singleQubitGate N p hadamard`.

## Sources

- M. Amy, A. N. Glaudell, N. J. Ross, Quantum 4 (2020), 252, Section 1, Theorem, item (iv) (the gate `ωH`, `ω = e^{iπ/4}`).
