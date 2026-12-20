/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Sequential.AlarmRunLength
import Mathlib.Tactic

/-! # Null and off-null run lengths for a Bernoulli likelihood-ratio alarm -/

open MeasureTheory Set Filter
open scoped ENNReal
open MathlibExt.Probability.Statistics

namespace MathlibExtTest.Probability.Statistics.AlarmRunLength

private noncomputable abbrev half : Ioo (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev alt : Ioo (0 : ℝ) 1 := ⟨3 / 4, by constructor <;> norm_num⟩
private noncomputable abbrev T := bernoulliAlarmTime half alt (1 / 4)
private abbrev ones : ℕ → ℕ := fun _ ↦ 1

-- Infinite mean coexists with a bounded eight-index observation window.
example : let P := bernoulliCountStream half
    P.real {ω | T ω = ⊤} ≥ 3 / 4 ∧ (∫⁻ ω, (T ω : ℝ≥0∞) ∂P) = ⊤ ∧
      (∫⁻ ω, min (T ω : ℝ≥0∞) 8 ∂P) ∈ Icc 6 8 := by
  obtain ⟨_, _, hnever, _, hmean, hcap⟩ := bernoulliAlarm_runLength half alt
    (show 1 / 4 ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  refine ⟨by norm_num at hnever ⊢; exact hnever, hmean, ?_⟩
  have hc : (8 : ℝ≥0∞) * ENNReal.ofReal (1 - 1 / 4) = 6 := by
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  simpa only [Nat.cast_ofNat, hc] using hcap 8

-- The fourth consecutive defect triggers the alarm at index three, not four.
private lemma alarm_index : T ones = 3 := by
  have hv := (bernoulliAlarm_all_defects (show 1 / 4 ∈ Ioo (0 : ℝ) 1 by
    constructor <;> norm_num)).1
  have hle : T ones ≤ (3 : ℕ) := by
    apply hittingAfter_le_of_mem (Nat.zero_le 3)
    change 1 / (1 / 4 : ℝ) ≤ bernoulliNullLR _ _ _ 3 _
    rw [hv 3]; norm_num
  have hnot : ¬ T ones ≤ (2 : ℕ) := by
    intro h
    obtain ⟨j, hj, hcross⟩ := hittingAfter_le_iff.1 h
    change 1 / (1 / 4 : ℝ) ≤ bernoulliNullLR _ _ _ j _ at hcross
    rw [hv j] at hcross
    have hj' := hj.2
    interval_cases j <;> norm_num at hcross
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hle.trans_lt (WithTop.coe_lt_top 3)).ne
  rw [← hk] at hle hnot ⊢
  have hk3 : k = 3 := by
    have ha := WithTop.coe_le_coe.1 hle
    have hb : ¬ k ≤ 2 := fun h ↦ hnot (WithTop.coe_le_coe.2 h)
    omega
  subst k; rfl

example : (∫⁻ ω, (T ω : ℝ≥0∞) ∂Measure.dirac ones) = 3 := by
  rw [lintegral_dirac, alarm_index]; norm_num

-- An invalid first count has likelihood factor zero; later successes cannot repair it.
example : T (fun i ↦ if i = 0 then 2 else 1) = ⊤ := by
  apply hittingAfter_eq_top_iff.2
  intro j _
  change ¬ 1 / (1 / 4 : ℝ) ≤ ∏ i ∈ Finset.range (j + 1), _
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ j)) (by simp [bernoulliLik])]
  norm_num

end MathlibExtTest.Probability.Statistics.AlarmRunLength
