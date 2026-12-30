/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ParisiFormula

/-!
# Tests for the Parisi formula

The formula is used at `β = 2`, `h = 1`, a low temperature with a nonzero field, to recover both
halves of the variational principle: the limit of the free energy lies below the replica-symmetric
value at `q₁ = 1 / 2`, and some admissible parameters come within any `ε > 0` of the limit. A last
test checks convergence to the same limit along the even subsequence `N ↦ 2 * N`.
-/

namespace MathlibExtTest.Probability.ParisiFormula

open Filter Topology MathlibExt.Probability.SherringtonKirkpatrick
open MathlibExt.Probability.ParisiFormulaWanted

/-- At `β = 2`, `h = 1` the free energy converges to a limit that is at most the replica-symmetric
value at `q₁ = 1 / 2`. -/
example : ∃ P₀ : ℝ, Tendsto (fun N : ℕ => freeEnergy 2 1 N) atTop (𝓝 P₀) ∧
    P₀ ≤ parisiFunctional (skCovariance 2) 1 1 (fun ℓ => if ℓ = 0 then 0 else 1)
      (fun ℓ => if ℓ = 0 then 0 else if ℓ = 1 then 1 / 2 else 1) := by
  obtain ⟨P₀, hglb, hlim⟩ := tendsto_freeEnergy_parisi 2 1 two_pos
  exact ⟨P₀, hlim, hglb.1 ⟨1, _, _,
    isParisiParameter_replicaSymmetric (by norm_num) (by norm_num), rfl⟩⟩

/-- At `β = 2`, `h = 1` the Parisi functional takes values arbitrarily close to the limit of the
free energy, so the free energy is eventually within `ε` of such a value. -/
example {ε : ℝ} (hε : 0 < ε) : ∃ (k : ℕ) (m q : ℕ → ℝ), IsParisiParameter k m q ∧
    ∀ᶠ N : ℕ in atTop, |freeEnergy 2 1 N - parisiFunctional (skCovariance 2) 1 k m q| < ε := by
  obtain ⟨P₀, hglb, hlim⟩ := tendsto_freeEnergy_parisi 2 1 two_pos
  obtain ⟨P, ⟨k, m, q, hp, rfl⟩, h1, h2⟩ :=
    hglb.exists_between (lt_add_of_pos_right P₀ (half_pos hε))
  refine ⟨k, m, q, hp, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε)] with N hN
  rw [Real.dist_eq, abs_lt] at hN
  rw [abs_lt]
  constructor <;> linarith

/-- With a negative field, the free energies along the even and along all system sizes have the
same limit. -/
example : ∃ P₀ : ℝ, Tendsto (fun N : ℕ => freeEnergy (1 / 2) (-3) N) atTop (𝓝 P₀) ∧
    Tendsto (fun N : ℕ => freeEnergy (1 / 2) (-3) (2 * N)) atTop (𝓝 P₀) := by
  obtain ⟨P₀, -, hlim⟩ := tendsto_freeEnergy_parisi (1 / 2) (-3) (by norm_num)
  exact ⟨P₀, hlim, hlim.comp (tendsto_id.const_mul_atTop' two_pos)⟩

end MathlibExtTest.Probability.ParisiFormula
