/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.CostFunctional
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Large-sample limit of costs for the typed Kingman coalescent

The test functional sees the whole path of the triple, not just its terminal value. The limiting
mutation law lives on the canonical space of counting paths, so the cost uses the very same jumps
as the mutation component.
-/

public section

open Filter MeasureTheory Topology

namespace Domains.Biology.PopulationGenetics.Coalescent.CostFunctional

/-- **Large-sample limit of coalescent cost functionals.** In the finite-alleles Kingman model
with mutation rate `θ/2 > 0` per lineage and irreducible forward stochastic matrix `P`, let `p`
satisfy the stationary sampling equations. Start the true backward chain at nonempty counts
`x n` for each positive `n`. Assume `x n / n` tends to a strictly positive vector `y` of sum one;
the finite sample need not have size exactly `n`.

At scaled counts `z`, charge a positive factor `c n v z` for the vector `v` removed. On the
positive orthant take continuous functions `aⱼ` and `bᵢⱼ ≥ 1`. Assume that on each lattice region
`zᵢ ≥ δ` for all `i`, `δ > 0`, the errors in `n(c n eⱼ z - 1) → aⱼ(z)` and
`c n (eⱼ - eᵢ) z → bᵢⱼ(z)` vanish uniformly.

For every `0 ≤ t < 1` the joint paths of cumulative product, scaled counts and marked mutation
counts at steps `⌊sn⌋`, `0 ≤ s ≤ t`, converge weakly in the Skorokhod `J₁` topology. The limit
has deterministic counts `Y(s) = (1-s)y` and independent Poisson processes `Mᵢⱼ` of intensities
`θ Pᵢⱼ yᵢ / (1-s)`. Its cost is `exp(∑ᵢ yᵢ ∫₀ˢ aᵢ(Y(u)) du)` times the product of `bᵢⱼ(Y(τ))`
over jumps `τ ≤ s` of each `Mᵢⱼ`. A silent mutation retains its type label as in the transition
rule of §3.1. The discrete path stays fixed after the last merger. Weak convergence is stated
as convergence of expectations for every bounded continuous joint test, with one probability
law for the limiting mutation paths common to all tests. Index zero does not affect the limit.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (arXiv:2412.06004v2, §2.1, Definitions 2.2 and 2.4–2.6, Assumptions 1.1,
3.1 and 3.2, Theorem 3.3 and §3.1)][faveroKoskela2026costs]. -/
theorem_wanted tendsto_sampleExpectation {d : ℕ} (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℕ) → ℝ) (x : ℕ → Fin d → ℕ) (y : Fin d → ℝ)
    (c : ℕ → (Fin d → ℤ) → (Fin d → ℝ) → ℝ)
    (a : Fin d → (Fin d → ℝ) → ℝ) (b : Fin d × Fin d → (Fin d → ℝ) → ℝ)
    (hθ : 0 < θ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin d)) (hirr : P.IsIrreducible)
    (hp : IsSamplingLaw θ P p) (hx : ∀ n : ℕ, 0 < n → x n ≠ 0)
    (hlim : Tendsto (fun n => scaled n (x n)) atTop (𝓝 y))
    (hy : ∀ i, 0 < y i) (hsum : ∑ i, y i = 1) (hc : HasCostLimits c a b)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ μ : Measure (MutationPaths d t), IsMutationLaw θ P y μ ∧
      ∀ g : JointPath d t → ℝ, IsJointTest g →
        Integrable (fun ω => g (limitPath y a b ht ω)) μ ∧
        Tendsto (fun n => sampleExpectation θ P p c n (x n) g) atTop
          (𝓝 (∫ ω, g (limitPath y a b ht ω) ∂μ))

end Domains.Biology.PopulationGenetics.Coalescent.CostFunctional
