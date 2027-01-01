/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SizeDependentSplitting

/-!
# Positivity and atomlessness of the linear replication limit

* `linearLimit_pos_and_atomless` gives almost sure positivity for positive initial populations and
  atomlessness when the splitting probability is strictly below one.
-/

@[expose] public section

namespace WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting

/-- **Positivity and continuity of the law of the linear replication limit.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1` and
`z₀ ≥ 1`. Then `linearLimit v U z₀ > 0` almost surely, and if `v < 1`, then
`μ {ω | linearLimit v U z₀ ω = x} = 0` for every real `x`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the paragraph
after Eq. (4) ("i.i.d. with the same continuous distribution as W") and Remark 2,
https://doi.org/10.1007/s00285-017-1154-1. -/
public theorem linearLimit_pos_and_atomless {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    (∀ᵐ ω ∂μ, 0 < linearLimit v U z₀ ω) ∧
      (v < 1 → ∀ x : ℝ, μ {ω | linearLimit v U z₀ ω = x} = 0)
    := by
  rcases lt_or_eq_of_le hv1 with hvlt | rfl
  · obtain ⟨_, hpos, hatom⟩ := linearLimit_properties hU hv0 hvlt hz₀
    exact ⟨hpos, fun _ => hatom⟩
  · refine ⟨?_, fun h => (lt_irrefl 1 h).elim⟩
    filter_upwards [linearLimit_ae_eq_of_one hU z₀] with ω hω
    rw [hω]
    exact Nat.cast_pos.mpr hz₀

end WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted
