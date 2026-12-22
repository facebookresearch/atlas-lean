/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ContinuedFractions.SternBrocot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the block boundaries of Stern–Brocot representations -/

namespace MetaMathlibExt

open GenContFract

-- The first block is empty when the first partial denominator is one.
example {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hi : Irrational α) (a : ℕ → ℕ)
    (ha : ∀ k, (GenContFract.of α).partDens.get? k = some (a k : ℝ)) (h : a 0 = 1) :
    sternBrocotRep α 0 = .R := by
  have hp : 1 ≤ a 1 := by exact_mod_cast of_one_le_get?_partDen (ha 1)
  have hl := (sternBrocotRep_tendsto_and_contFract α hα hi a ha).2 0 1
  simpa [Finset.sum_range_succ, h] using hl (by simp [h]) (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h]
    omega)

-- For √2 - 1 = [0; 2, 2, ...] the first, shortened block has length one, then
-- two right steps precede the next left step.
example :
    let α := Real.sqrt 2 - 1
    Filter.Tendsto (fun j => natPairToReal (sternBrocotFrac α j)) Filter.atTop (nhds α) ∧
      sternBrocotRep α 0 = .L ∧ sternBrocotRep α 1 = .R ∧
      sternBrocotRep α 2 = .R ∧ sternBrocotRep α 3 = .L := by
  intro α
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hα : α ∈ Set.Ioo 0 1 := by
    dsimp [α]
    constructor <;> nlinarith [Real.sqrt_nonneg 2]
  have hi : Irrational α := by simpa [α] using irrational_sqrt_two.sub_natCast 1
  have hinv : α⁻¹ = α + 2 := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [α]
    nlinarith
  have hf : Int.fract α = α := Int.fract_eq_self.mpr ⟨hα.1.le, hα.2⟩
  have hq : IntFractPair.of α⁻¹ = ⟨2, α⟩ := by
    rw [hinv]
    have hfl : ⌊α + 2⌋ = 2 :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [hα.1, hα.2])
    simp [IntFractPair.of, Int.fract, hfl]
  have hd (k : ℕ) : (GenContFract.of α).partDens.get? k = some ((2 : ℕ) : ℝ) := by
    have hs' : IntFractPair.stream α (k + 1) = some ⟨2, α⟩ := by
      induction k with
      | zero =>
        rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero α)
          (show Int.fract α ≠ 0 by rw [hf]; exact hi.ne_zero)]
        simpa only [show (IntFractPair.of α).fr = α from hf] using congrArg some hq
      | succ k ih =>
        rw [IntFractPair.stream_succ_of_some ih hi.ne_zero, hq]
    simpa using partDen_eq_s_b (get?_of_eq_some_of_succ_get?_intFractPair_stream hs')
  obtain ⟨ht, hl⟩ := sternBrocotRep_tendsto_and_contFract α hα hi (fun _ => 2) hd
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · exact hl 0 0 (by decide) (by decide)
  · exact hl 1 1 (by decide) (by decide)
  · exact hl 2 1 (by decide) (by decide)
  · exact hl 3 2 (by decide) (by decide)

end MetaMathlibExt
