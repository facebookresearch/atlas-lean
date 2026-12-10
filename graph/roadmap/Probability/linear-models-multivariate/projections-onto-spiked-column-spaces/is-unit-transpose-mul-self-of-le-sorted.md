# The loading matrix has full column rank

For a real `m × k` loading matrix `Γ`, a symmetric
`k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of
columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`). Then `Γᵀ Γ` is
invertible: `Γ` has full column rank.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1.
