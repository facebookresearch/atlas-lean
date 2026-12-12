# Greedy minima are the successive minima

Let `Y` be a real `g × g` matrix,
`Q(x) = ᵗx Y x`, and `v` greedy successive minima vectors of `Q` on `ℤ^g`
(`Matrix.IsGreedyMinima`). Then `λ_k = Q(v_k)` is the least `c` such that
`{y ∈ ℤ^g : Q(y) ≤ c}` contains `k` linearly independent vectors; in the zero-based indexing by
`Fin g`, `Q(v k)` is the least `c` for which there are `k + 1` integral vectors, linearly
independent over `ℝ`, with `Q ≤ c`.

The vectors `v i`, `i ≤ k`, are linearly independent with `Q(v i) ≤ Q(v k)`. Conversely, `k + 1`
linearly independent integral vectors do not all lie in the span of the `v i`, `i < k`, of
dimension at most `k`, and one outside it has `Q(v k) ≤ Q` by the minimality of `v k`.

When `Y` is positive definite, this least threshold is the square of the corresponding
successive minimum for the norm `x ↦ √(Q(x))`. No positive definiteness is assumed here, and
then `√Q` need not be a norm: for `g = 1` and `Y = 0`, the least threshold is `0`.

## Sources

- O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv University, Fall 2004, Lecture 1, §3, Definition 7, p. 5 (the successive minima `λ_i(Λ) = inf {r | dim(span(Λ ∩ B(0, r))) ≥ i}` for a norm ball `B(0, r)`; for positive definite `Y`, `Λ = ℤ^g` and the norm `√Q`, they are the square roots of the least thresholds).
