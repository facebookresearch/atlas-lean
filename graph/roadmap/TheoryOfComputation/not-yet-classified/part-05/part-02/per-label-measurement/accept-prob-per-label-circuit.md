# Per-label expectation identity

Let the addresses `addr` be
injective with every `addr i < N`, and let the ancilla satisfy
`0 < anc < N` and `addr i ≠ anc` for every `i`. On a state with a clean
ancilla (zero amplitude at every basis state whose ancilla bit is `1`), the
acceptance weight of the circuit is `(‖ψ‖² - σ ⟨ψ|P_emb|ψ⟩) / 2`, where
`σ = -1` when `neg` holds and `σ = 1` otherwise. It is a probability only
for a unit state, the case of `acceptProb_perLabelCircuit_signOne`.
