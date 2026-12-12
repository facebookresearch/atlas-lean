# Successive minima of a positive definite form on the integral lattice

Let `Y` be a
positive definite real symmetric `g × g` matrix and `Q(x) = ᵗx Y x`. There are linearly
independent `v₁, …, v_g ∈ ℤ^g` such that each `v_k` minimizes `Q` over the integral vectors
outside `span_ℝ(v₁, …, v_{k-1})` (`Matrix.IsGreedyMinima`), and, with `λ_k = Q(v_k)`:

1. `0 < λ₁ ≤ λ₂ ≤ ⋯ ≤ λ_g` (every `λ_k` is positive);
2. for `0 ≤ k < g`, every `y ∈ ℤ^g` outside `span_ℝ(v₁, …, v_k)` has `Q(y) ≥ λ_{k+1}`;
3. `λ_k` is the least `λ` such that `{y ∈ ℤ^g : Q(y) ≤ λ}` contains `k` linearly independent
   vectors; so the `λ_k`, the successive minima of `Q` on `ℤ^g`, do not depend on the choice of
   the `v_k`, and, for `g ≥ 1`, `λ₁ = min {Q(y) : y ∈ ℤ^g, y ≠ 0}`.

In the zero-based indexing by `Fin g`, `v k` is `v_{k+1}`: item 2 reads `Q(v k) ≤ Q(y)` for `y`
outside the span of the `v i`, `i < k`, and item 3 counts `k + 1` vectors for `v k`.

## Sources

- O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv University, Fall 2004, Lecture 1, §3, Definition 7, p. 5 (successive minima), and Claim 7, p. 6 (they are attained).
