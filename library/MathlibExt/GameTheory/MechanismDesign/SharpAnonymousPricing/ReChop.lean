/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.FamilyStep

@[expose] public section

/-! # Selling quantiles on `[0, 1]`

`sellQuantile_congr_on`: selling quantiles depend only on the curve on `[0, 1]`. Re-applying
Lemma 6 at the maximizer is the public `JQCompact.exists_lt_chord_of_lt` (with
`integral_anonymousReceipt_cons_chop_le_one`); the former scalar `rechop_feasible` and
`chop_raiseChop` had no other caller and were removed. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- If `r q = s q` for every `q ∈ [0, 1]`, then `sellQuantile r p = sellQuantile s p` for any
`p`. -/
lemma sellQuantile_congr_on {r s : ℝ → ℝ} (h : ∀ q ∈ Icc (0 : ℝ) 1, r q = s q) (p : ℝ) :
    sellQuantile r p = sellQuantile s p := by
  have hset : sellSet r p = sellSet s p := by
    ext q
    constructor
    · rintro ⟨hq, h'⟩; exact ⟨hq, by rw [← h q hq]; exact h'⟩
    · rintro ⟨hq, h'⟩; exact ⟨hq, by rw [h q hq]; exact h'⟩
  unfold sellQuantile; rw [hset]

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
