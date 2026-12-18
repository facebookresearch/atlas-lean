# Applying a two-qubit gate

For a two-qubit gate with unitary `U` on qubits `i` and `j`
and a state vector `ψ` on `N` qubits, the result has value
$\sum_{b \in \{0,1\}^2} U_{(s_i, s_j), b} \, \psi(s[b])$ at a basis index `s`, where `s_k` is bit
`k` of `s` and `s[b]` is `s` with bits `i` and `j` replaced by the two bits of `b`.
