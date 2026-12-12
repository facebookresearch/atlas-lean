# ℓ²–ℓ¹ projection bound

For a real `m × k` loading matrix `Γ`, a symmetric `k × k` matrix
`V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of columns of `Γ` and
`λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that every diagonal entry of `S` is at
most `M`. Then a vector's projection onto the column space of `Γ` is small when the vector has small
`ℓ¹` norm: `‖P_Γ b‖₂ ≤ √(M / τ) ‖b‖₁` for every `b ∈ ℝ^m`. The bound is attained, for instance,
when `Γ` is the all-ones column, `V = (1)`, `τ` is the number of rows, `M = 1` and `b` is a
standard basis vector.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1.
