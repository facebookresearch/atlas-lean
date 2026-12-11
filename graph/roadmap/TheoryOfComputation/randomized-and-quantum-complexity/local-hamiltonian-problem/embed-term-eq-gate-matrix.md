# Term embeddings are gate matrices

The embedding of a 2-local term into `n` qubits equals
`gateMatrix n` of the same triple read as a gate. The agreement condition of `embedTerm` ranges
over all qubits `k ≠ i, j` and that of `gateMatrix` over the qubits `k < n` other than `i, j`;
they coincide because the bits of an index below `2 ^ n` vanish from position `n` on.
