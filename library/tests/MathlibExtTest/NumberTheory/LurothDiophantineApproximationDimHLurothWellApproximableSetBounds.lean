/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothDiophantineApproximationDimHLurothWellApproximableSetBounds

open Filter MeasureTheory
open scoped ENNReal

namespace MetaMathlibExt

example : dimH (lurothWellApproximableSet (fun _ => 1)) = 1 := by
  have h := dimH_lurothWellApproximableSet_bounds (fun _ => 1) (fun _ => zero_lt_one)
    (fun _ => le_rfl)
  have hu : upperOrderAtInfinity (fun _ => 1) = 0 := by
    simp [upperOrderAtInfinity, limsup_const]
  have hl : lowerOrderAtInfinity (fun _ => 1) = 0 := by
    simp [lowerOrderAtInfinity, liminf_const]
  rw [hu, hl] at h
  simpa using le_antisymm h.2 h.1

example : dimH (lurothWellApproximableSet (fun q => ((max 1 q : ℕ) : ℝ)⁻¹)) =
    (2 : ℝ≥0∞)⁻¹ := by
  let ψ := fun q : ℕ => ((max 1 q : ℕ) : ℝ)⁻¹
  have hq (q : ℕ) : (1 : ℝ) ≤ (max 1 q : ℕ) := by exact_mod_cast le_max_left 1 q
  have h := dimH_lurothWellApproximableSet_bounds ψ
    (fun q => inv_pos.mpr (zero_lt_one.trans_le (hq q)))
    (fun q => inv_le_one_of_one_le₀ (hq q))
  have hratio : ∀ᶠ q : ℕ in atTop,
      ENNReal.ofReal (-Real.log (ψ q) / Real.log q) = 1 := by
    filter_upwards [orderRatio_rpow_inv 1, eventually_ge_atTop 1] with q hq hq'
    unfold ψ
    rw [max_eq_right hq']
    rwa [Real.rpow_one, ENNReal.ofReal_one] at hq
  have hu : upperOrderAtInfinity ψ = 1 := by
    rw [upperOrderAtInfinity, limsup_congr hratio, limsup_const]
  have hl : lowerOrderAtInfinity ψ = 1 := by
    rw [lowerOrderAtInfinity, liminf_congr hratio, liminf_const]
  rw [hu, hl, one_add_one_eq_two] at h
  exact le_antisymm h.2 h.1

example (ψ : ℕ → ℝ) (hpos : ∀ q, 0 < ψ q) (hle : ∀ q, ψ q ≤ 1)
    (horder : lowerOrderAtInfinity ψ = ∞) :
    dimH (lurothWellApproximableSet ψ) = 0 := by
  have h := (dimH_lurothWellApproximableSet_bounds ψ hpos hle).2
  exact le_antisymm (by simpa [horder] using h) bot_le

end MetaMathlibExt
