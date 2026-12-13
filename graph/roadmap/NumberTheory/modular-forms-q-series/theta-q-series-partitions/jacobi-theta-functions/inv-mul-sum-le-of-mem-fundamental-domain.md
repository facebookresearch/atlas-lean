# David's Lemma 6.1: comparison with the diagonal on Siegel's fundamental domain

For every
`τ ∈ 𝔉_g`, with `Y = Im τ`, and every `v ∈ ℝ^g`,
`(g μ_g)⁻¹ ∑ᵢ Yᵢᵢ vᵢ² ≤ ᵗv Y v`, with `μ_g = g^g (9/4)^((g-1)(g-2)/2)`
(`Matrix.minkowskiReducedConst`). Condition S. 3 makes `Y` reduced in the sense of Minkowski
(`Siegel.SiegelS3.isMinkowskiReduced`), and `Y` is positive definite, so this is
`Matrix.IsMinkowskiReduced.inv_mul_sum_diag_mul_sq_le` for `Y`, the comparison of a reduced form
with its diagonal from Minkowski's fundamental inequality `Y₀₀ ⋯ Y_{g-1,g-1} ≤ μ_g det Y`. For
`g = 0` both sides are `0`.

The constant is that of `Matrix.IsMinkowskiReduced.inv_mul_sum_diag_mul_sq_le`.

## Sources

- S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160, §6, Lemme 6.1, p. 157 (a constant `c₀ > 0` depending only on `g` with `ᵗn Y n ≥ c₀ ∑ᵢ nᵢ² yᵢ` for `τ ∈ 𝔉_g` and `n ∈ ℝ^g`); David's proof refers to J.-I. Igusa, *Theta functions*, Springer, 1972, Chapter V, §4, as cited by David.
