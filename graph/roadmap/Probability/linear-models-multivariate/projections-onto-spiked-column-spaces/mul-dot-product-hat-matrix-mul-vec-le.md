# Loewner bound for the projection

For a real `m × k` loading matrix `Γ`, a symmetric `k × k`
matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of columns of
`Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`). Then `τ P_Γ ≤ S` in the Loewner
order: `τ vᵀ P_Γ v ≤ vᵀ S v` for every `v ∈ ℝ^m`, with `P_Γ = Γ (Γᵀ Γ)⁻¹ Γᵀ` the hat matrix
(`hatMatrix`).

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1.
