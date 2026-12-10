# Entries of the projected coefficient matrix

For a real `m × k` loading matrix `Γ`, a
symmetric `k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the
number of columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that
every diagonal entry of `S` is at most `M`. Then for every `m × d` matrix `B`,
`|(P_Γ B)_iℓ| ≤ (M / τ) ‖B_ℓ‖₁`, where `B_ℓ` is the `ℓ`-th column of `B`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1, display (A.1).
