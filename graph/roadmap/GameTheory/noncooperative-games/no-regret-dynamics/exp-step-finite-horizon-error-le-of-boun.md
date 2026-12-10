# Finite-horizon error from bounded fitness

Let `f` be continuous and let `x` solve the
replicator equation for `f` with `x 0` in the simplex. Let `0 ≤ K`, `0 < h` and `h G ≤ 1`, and
suppose that for all `p, q` in the simplex `|f p i| ≤ G` for every strategy `i`,
`‖field f p‖ ≤ M` and `‖field f p - field f q‖ ≤ K ‖p - q‖` (sup norm). Then for every `y₀` in
the simplex and every `k : ℕ` with `k h ≤ H`,
`‖(expStep f h)^[k] y₀ - x (k h)‖ ≤ exp (K H) (‖y₀ - x 0‖ + (18 G² + K M) H h)`.
