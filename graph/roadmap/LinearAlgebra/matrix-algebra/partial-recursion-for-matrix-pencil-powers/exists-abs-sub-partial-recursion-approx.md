# Asymptotic error of the partial-recursion approximation

Let `u` and `v` be real vectors,
`P`, `Q` and `Π` (the argument `Pl`) real square matrices indexed by a finite type and `λ > 0` (the
argument `lam`), and write `F_k` for the coefficient vectors of `(P̃ + y Q̃)ⁱ v`, with `P̃ = λ⁻¹ P`
and `Q̃ = λ⁻¹ Q`. If `‖P̃ⁿ w - Π w‖ ≤ K νⁿ ‖w‖` for every `n : ℕ` and every vector `w`, with
`0 ≤ ν < 1`, then for every `k : ℕ` there are `c ≥ 0` and `α₀` such that
`|λⁿ (u ⬝ F_k(n)) - partialRecursionApprox u P Q v λ n k α| ≤ λⁿ C(n - α, k) c ν^{α/(k+1)}` for all
`α ≥ α₀` and `n ≥ α`.

Corrected from the source's printed coefficients: `partialRecursionApprox` uses the derived Newton
coefficients `C(n - α, r)`, correcting the misprinted `C(ℓ - m - α - k + j', k)` of Corollary 11
(here `n = ℓ - m`).

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3, Corollary 11.
