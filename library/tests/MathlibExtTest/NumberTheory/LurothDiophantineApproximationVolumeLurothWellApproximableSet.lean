/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.LurothDiophantineApproximationVolumeLurothWellApproximableSet

/-! # Tests for the Tan–Zhou theorem -/

namespace MathlibExtTest.NumberTheory.LurothDiophantineApproximationVolumeLurothWellApproximableSet

open MetaMathlibExt MeasureTheory

example : volume (lurothWellApproximableSet (fun q => ((q : ℝ) + 1)⁻¹ ^ 2)) = 0 := by
  let ψ (q : ℕ) := ((q : ℝ) + 1)⁻¹ ^ 2
  have hpos (q : ℕ) : 0 < ψ q := by dsimp [ψ]; positivity
  have hle (q : ℕ) : ψ q ≤ 1 := by
    dsimp only [ψ]
    exact pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]))
  have hmono : Antitone ψ := by
    intro m n hmn
    dsimp [ψ]
    gcongr
  apply (volume_lurothWellApproximableSet ψ hpos hle ⟨1, by norm_num [ψ]⟩ hmono).1
  have hs : Summable (fun q : ℕ => 2 * ((q : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left 2
  refine hs.of_norm_bounded fun q => ?_
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ha : 0 < (q : ℝ) + 1 := by positivity
  have hl : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have he : -ψ q * Real.log (ψ q) =
      2 * (((q : ℝ) + 1) ^ 2)⁻¹ * Real.log ((q : ℝ) + 1) := by
    simp only [ψ, Real.log_pow, Real.log_inv, inv_pow, Nat.cast_ofNat]
    ring
  rw [he, mul_div_assoc, Real.norm_of_nonneg
    (mul_nonneg (by positivity) (div_nonneg hl hq))]
  by_cases hq₀ : q = 0
  · simp [hq₀]
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq₀)
  calc
    _ ≤ 2 * (((q : ℝ) + 1) ^ 2)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hq').2 (by linarith [Real.log_le_sub_one_of_pos ha]))
        (by positivity)
    _ = 2 * (((q : ℝ) + 1) ^ 2)⁻¹ := mul_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by gcongr; linarith))
      (by norm_num)

example : volume (lurothWellApproximableSet (fun _ => (1 / 2 : ℝ))) = 1 := by
  apply (volume_lurothWellApproximableSet (fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun _ => by norm_num) ⟨0, by norm_num⟩ (fun _ _ _ => le_rfl)).2
  intro h
  let c := -(1 / 2 : ℝ) * Real.log (1 / 2)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (Real.log_neg (by norm_num) (by norm_num)).ne
  change Summable (fun q : ℕ => c / (q : ℝ)) at h
  simp only [div_eq_mul_inv] at h
  exact Real.not_summable_natCast_inv ((summable_mul_left_iff hc).mp h)

end MathlibExtTest.NumberTheory.LurothDiophantineApproximationVolumeLurothWellApproximableSet
