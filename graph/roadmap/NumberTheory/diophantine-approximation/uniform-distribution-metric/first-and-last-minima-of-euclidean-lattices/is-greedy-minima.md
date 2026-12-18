# Greedy successive minima

**Greedy successive minima** of a positive definite form on `ℤ^g`. For a real
`g × g` matrix `Y` with quadratic form `Q(x) = ᵗx Y x`, a family `v₁, …, v_g` of integral
vectors, indexed by `Fin g` (so that `v k` is $v_{k+1}$), is *greedy* when, for every `k`,
1. `v_k ∉ span_ℝ(v₁, …, v_{k-1})`, and
2. every integral `y ∉ span_ℝ(v₁, …, v_{k-1})` has `Q(v_k) ≤ Q(y)`,
that is, `v_k` minimizes `Q` over the integral vectors outside `span_ℝ(v₁, …, v_{k-1})`.
The values `λ_k = Q(v_k)` are a variant of the successive minima of Regev's Definition 7 for the
lattice `ℤ^g` with the norm `√Q`: when `Y` is positive definite they satisfy
`0 < λ₁ ≤ ⋯ ≤ λ_g`, and, for `g ≥ 1`, `λ₁` is the least value of `Q` on `ℤ^g ∖ {0}`.

## Sources

- O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv University, Fall 2004, Lecture 1, §3, Definition 7, p. 5 (successive minima), and Claim 7, p. 6 (they are attained).
