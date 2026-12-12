# Convergence on a finite horizon

Let `f` be continuous and let `x` solve the replicator
equation for `f` with `x 0` in the simplex. Let `0 ≤ K` and `0 ≤ Cs`, and suppose that for all
`p, q` in the simplex `‖field f p‖ ≤ M`, `‖field f p - field f q‖ ≤ K ‖p - q‖`, and for every
`h ∈ (0, h₀]`, `‖expStep f h p - p - h • field f p‖ ≤ Cs h²`. Let steps `h m ∈ (0, h₀]` tend to
`0` and starts `y₀ m` in the simplex satisfy `‖y₀ m - x 0‖ → 0`. Then for every `ε > 0`, for all
large `m`, every `k : ℕ` with `k h m ≤ H` has `‖(expStep f (h m))^[k] (y₀ m) - x (k h m)‖ ≤ ε`.
