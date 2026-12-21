# Accept Prob per Label Circuit sign One

For a unit state, the acceptance probability in `signOne` form (with
`signOne 0 = +1`), the shape consumed by the Pauli-test acceptance identity.
Let the addresses `addr` be injective with every `addr i < N`, let the
ancilla satisfy `0 < anc < N` and `addr i ≠ anc` for every `i`, and let `ψ`
have a clean ancilla (zero amplitude at every basis state whose ancilla bit
is `1`) and `sqNorm ψ = 1`. Then the circuit with sign `neg = (c < 0)`
accepts with probability `(1 - signOne c * ⟨ψ|P_emb|ψ⟩) / 2`.
