# Frobenius bound by the entrywise ℓ¹ norm

For a real `m × k` loading matrix `Γ`,
a symmetric `k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the
number of columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that
every diagonal entry of `S` is at most `M`. Then for every `m × d` matrix `B`,
`‖P_Γ B‖_F ≤ √(M / τ) ‖B‖_(1,1)`, where `‖B‖_(1,1) = ∑_(i,ℓ) |B_iℓ|`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, Proposition 1, and Appendix A.
