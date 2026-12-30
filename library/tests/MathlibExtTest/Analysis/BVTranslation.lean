/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Analysis.BVTranslation

/-!
# Sharpness of the translation bound

Translating the indicator of the closed unit interval by one half changes it on two
intervals of length one half. Its two jumps give total variation two.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MathlibExt

private noncomputable def pulse : ℝ → ℝ := (Icc 0 1).indicator fun _ ↦ 1

-- This cumulative count increases by one at each of the two jumps.
private noncomputable def jumps (x : ℝ) : ℝ := if x < 0 then 0 else if x ≤ 1 then 1 else 2

private lemma pulse_increment {x y : ℝ} (hxy : x ≤ y) :
    |pulse y - pulse x| ≤ jumps y - jumps x := by
  simp only [pulse, indicator_apply, mem_Icc, jumps]
  split_ifs <;> norm_num at * <;> grind

private lemma pulse_variation_le (s : Set ℝ) : eVariationOn pulse s ≤ 2 := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (q := (2 : ℝ)) ?_).trans_eq (by norm_num)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (jumps (u (i + 1)) - jumps (u i)) :=
      Finset.sum_le_sum fun i _ ↦ pulse_increment (hu (Nat.le_succ i))
    _ = jumps (u n) - jumps (u 0) := Finset.sum_range_sub (jumps ∘ u) n
    _ ≤ 2 := by unfold jumps; split_ifs <;> norm_num

private lemma integral_pulse_half : ∫ x, |pulse (x + 1 / 2) - pulse x| = 1 := by
  let L := Ico (-(1 / 2 : ℝ)) 0
  let R := Ioc (1 / 2 : ℝ) 1
  let one : ℝ → ℝ := fun _ ↦ 1
  have hsplit (x : ℝ) : |pulse (x + 1 / 2) - pulse x| = L.indicator one x + R.indicator one x := by
    simp only [pulse, L, R, one, indicator_apply, mem_Icc, mem_Ico, mem_Ioc]
    split_ifs <;> norm_num at * <;> grind
  have hl : Integrable (L.indicator one) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const measure_Ico_lt_top.ne)
  have hr : Integrable (R.indicator one) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  simp_rw [hsplit]
  rw [integral_add hl hr, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ioc]
  norm_num [L, R, one, setIntegral_const, Real.volume_real_Ico, Real.volume_real_Ioc]

private theorem pulse_attains_bound :
    let A := {x : ℝ | ∀ a > 0, Tendsto
      (fun r ↦ volume.real ({z | a ≤ |pulse z - pulse x|} ∩ Ioo (x - r) (x + r)) / (2 * r))
      (𝓝[>] 0) (𝓝 0)}
    eVariationOn pulse A = 2 ∧ (∫ x, |pulse (x + 1 / 2) - pulse x|) = 1 ∧
      (∫ x, |pulse (x + 1 / 2) - pulse x|) = |(1 / 2 : ℝ)| * (eVariationOn pulse A).toReal := by
  intro A
  have hf : Integrable pulse :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have hupper := pulse_variation_le A
  have hv : BoundedVariationOn pulse A := ne_top_of_le_ne_top (by norm_num) hupper
  have hbound := integral_abs_sub_translate_le hf hv (1 / 2)
  rw [integral_pulse_half, abs_of_pos (by norm_num)] at hbound
  have hreal : (eVariationOn pulse A).toReal = 2 := by
    have hle := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hupper
    norm_num at hle
    linarith
  refine ⟨?_, integral_pulse_half, ?_⟩
  · rw [← ENNReal.ofReal_toReal hv, hreal]
    norm_num
  · rw [integral_pulse_half, hreal]
    norm_num

end MathlibExt
