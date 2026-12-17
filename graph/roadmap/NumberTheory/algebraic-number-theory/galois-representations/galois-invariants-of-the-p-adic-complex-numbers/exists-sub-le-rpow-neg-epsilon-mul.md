# The Ax–Sen lemma in characteristic `0`, with the constant `ε(d)`

The bound that the proof
of Fontaine–Ouyang, Proposition 4.3, pp. 89–90, establishes by induction on `d`.

Let `L` be an algebraically closed field of characteristic `0`, algebraic over a field `E`, and
`v : Valuation L ℝ≥0` with `v (σ x) = v x` for all `σ ∈ Gal(L / E)` and `x ∈ L`. Let `p` be a prime
with `v p < 1`. Let `α ∈ L`, `d = [E(α) : E]` the degree of `minpoly E α`, and `r : ℝ≥0` with
`v (α' - α) ≤ r` for every root `α'` of `minpoly E α` in `L`. Then there is `a ∈ E` with
`v (α - a) ≤ v p ^ (-ε(d)) * r`, where `ε = AxSen.epsilon p`.

With the additive valuation `w = -log v` and `r` the largest `v (α' - α)`, this is
`w(α - a) ≥ Δ_E(α) - ε(d) w(p)`.
