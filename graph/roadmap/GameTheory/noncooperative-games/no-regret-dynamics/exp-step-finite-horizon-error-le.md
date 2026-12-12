# Finite-horizon error of the exponential step

Let `f` be continuous and let `x` solve the
replicator equation for `f` with `x 0` in the simplex. Let `0 ≤ K`, `0 ≤ Cs` and `0 < h`, and
suppose that for all `p, q` in the simplex (sup norm) `‖field f p‖ ≤ M`,
`‖field f p - field f q‖ ≤ K ‖p - q‖` and `‖expStep f h p - p - h • field f p‖ ≤ Cs h²`. Then
for every `y₀` in the simplex and every `k : ℕ` with `k h ≤ H`,
`‖(expStep f h)^[k] y₀ - x (k h)‖ ≤ exp (K H) (‖y₀ - x 0‖ + (Cs + K M) H h)`.
