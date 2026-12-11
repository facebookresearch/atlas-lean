# Error of the partial-recursion approximation

Let `u` and `v` be real vectors, `P` and `Q`
real square matrices indexed by a finite type, `λ > 0` (the argument `lam`) and `α ≤ n`, and write
`F_k`, `D^j_k` for the coefficient vectors of `(P̃ + y Q̃)ⁱ v` and their differences, with
`P̃ = λ⁻¹ P` and `Q̃ = λ⁻¹ Q`. If `‖D^k_k(i) - D^k_k(α + k)‖ ≤ ε` for every `i ≥ α + k`, then
`|λⁿ (u ⬝ F_k(n)) - partialRecursionApprox u P Q v λ n k α| ≤ λⁿ (∑_q |u_q|) C(n - α, k) ε`.

Corrected from the source's printed coefficients: `partialRecursionApprox` uses the derived Newton
coefficients `C(n - α, r)`, correcting the misprinted `C(ℓ - m - α - k + j', k)` of Corollary 11
(here `n = ℓ - m`).

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3, Corollary 11.
