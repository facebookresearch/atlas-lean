# No Atlas block encoding of the controlled `R_k`, `k ≥ 3`

For qubits `c, t < n` and
`k ≥ 3`, the data-register block with clean ancillas of a list of Atlas gates, well-formed or
not, is never a nonzero multiple of `controlledR n c t k`: the entries of `controlledR n c t k`
at a basis state whose qubits `c` and `t` read `1` and at the basis state `0` have ratio
`e^{2πi/2^k}`, which is not in `ℚ(i)`. For `c = t` the matrix is the phase gate `R_k` on
qubit `c`.
