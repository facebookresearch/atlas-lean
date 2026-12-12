# Frobenius bound by the largest column norm

For a real `m × k` loading matrix `Γ`, a
symmetric `k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the
number of columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that
every diagonal entry of `S` is at most `M`. If every column `B_ℓ` of an `m × d` matrix `B` has
`‖B_ℓ‖₁ ≤ β`, then `‖P_Γ B‖_F ≤ √(M d / τ) β`; so `‖P_Γ B‖_F ≤ √(M d / τ) max_ℓ ‖B_ℓ‖₁`, which tends
to `0` when `max_ℓ ‖B_ℓ‖₁ = o(√τ)` for fixed `d` and `M`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, Proposition 1, and Appendix A.
