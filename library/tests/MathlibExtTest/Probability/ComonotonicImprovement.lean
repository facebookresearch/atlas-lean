/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ComonotonicImprovement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Comonotonic improvement on the unit interval

Lebesgue measure on `(0, 1)` is atomless, so the theorems apply on this probability space. There,
the allocation `(1_{(-∞, 1/2]}, 1_{(1/2, ∞)})` of the constant aggregate `1` has a comonotonic
improvement whose first coordinate has mean `1/2` and stop-loss transform at most `1/4` at the
retention `1/2`.
-/

namespace MathlibExtTest.ComonotonicImprovement

open MeasureTheory ProbabilityTheory Set
open WantedExt.Economics.ComonotonicImprovement

/-- Lebesgue measure on `(0, 1)`. -/
private noncomputable abbrev P : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance instIsProbabilityMeasureP : IsProbabilityMeasure P :=
  ⟨by simp [P]⟩

/-- Lebesgue measure on `(0, 1)` is atomless: a measurable set of positive measure is cut at a
level `t` below which it carries half of its measure. -/
private theorem isAtomless_P : IsAtomless P := by
  intro s hs hpos
  set g : ℝ → ℝ := fun t => P.real (s ∩ Iic t) with hg
  have hstep : ∀ x y, x ≤ y → g y ≤ g x + (y - x) := by
    intro x y hxy
    have hunion : s ∩ Iic y = (s ∩ Iic x) ∪ (s ∩ Ioc x y) := by
      ext ω
      simp only [mem_inter_iff, mem_Iic, mem_union, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : ω ≤ x
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, lt_of_not_ge h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, -, h3⟩)
        · exact ⟨h1, h2.trans hxy⟩
        · exact ⟨h1, h3⟩
    have hdisj : Disjoint (s ∩ Iic x) (s ∩ Ioc x y) :=
      Set.disjoint_left.2 fun ω h1 h2 => (not_lt_of_ge h1.2) h2.2.1
    have hIoc : P.real (s ∩ Ioc x y) ≤ y - x := by
      refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hxy) ?_
      calc P (s ∩ Ioc x y) ≤ P (Ioc x y) := measure_mono inter_subset_right
        _ ≤ volume (Ioc x y) := Measure.restrict_le_self _
        _ = ENNReal.ofReal (y - x) := Real.volume_Ioc
    simp only [hg]
    rw [hunion, measureReal_union hdisj (hs.inter measurableSet_Ioc)]
    linarith
  have hmono : Monotone g := fun x y hxy =>
    measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hxy))
  have hcont : Continuous g := by
    refine (LipschitzWith.of_le_add fun x y => ?_).continuous
    rcases le_total x y with hxy | hxy
    · exact (hmono hxy).trans (le_add_of_nonneg_right dist_nonneg)
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact hstep y x hxy
  have hg0 : g 0 = 0 := by
    have h0 : s ∩ Iic 0 ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h1⟩, h2, -⟩
      linarith
    simp only [hg, P, measureReal_restrict_apply (hs.inter measurableSet_Iic), h0,
      measureReal_empty]
  have hg1 : g 1 = P.real s := by
    have h1 : s ∩ Iic 1 ∩ Ioo (0 : ℝ) 1 = s ∩ Ioo 0 1 := by
      ext ω
      simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.2.le⟩, h2⟩
    simp only [hg, P, measureReal_restrict_apply (hs.inter measurableSet_Iic),
      measureReal_restrict_apply hs, h1]
  have hPs : 0 < P.real s := ENNReal.toReal_pos hpos.ne' (measure_ne_top P s)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show P.real s / 2 ∈ Icc (g 0) (g 1) by
      rw [hg0, hg1]
      constructor <;> linarith)
  have hgt : P.real (s ∩ Iic t) = P.real s / 2 := ht
  refine ⟨s ∩ Iic t, inter_subset_left, hs.inter measurableSet_Iic, ?_, ?_⟩
  · exact (ENNReal.toReal_pos_iff.1 (show 0 < P.real (s ∩ Iic t) by rw [hgt]; linarith)).1
  · exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) (measure_ne_top P s)).1
      (show P.real (s ∩ Iic t) < P.real s by rw [hgt]; linarith)

/-- The allocation `(1_{(-∞, 1/2]}, 1_{(1/2, ∞)})` of the constant aggregate `1`. -/
private noncomputable def X : Fin 2 → ℝ → ℝ :=
  ![(Iic (1 / 2 : ℝ)).indicator fun _ => 1, (Ioi (1 / 2 : ℝ)).indicator fun _ => 1]

/-- Under Lebesgue measure on `(0, 1)`, the half-line `(-∞, 1/2]` has probability `1/2`. -/
private theorem measureReal_Iic_half : P.real (Iic (1 / 2 : ℝ)) = 1 / 2 := by
  have h : Iic (1 / 2 : ℝ) ∩ Ioo 0 1 = Ioc 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [measureReal_restrict_apply measurableSet_Iic, h, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Under Lebesgue measure on `(0, 1)`, the allocation `X` of `1` has a comonotonic improvement
`Y`: its coordinates are nonnegative and sum to `1`, its first coordinate has mean `1/2`, and its
stop-loss transform at the retention `1/2` is at most that of `1_{(-∞, 1/2]}`, which is `1/4`. -/
example : ∃ Y : Fin 2 → ℝ → ℝ, (∀ i, ∀ᵐ ω ∂P, 0 ≤ Y i ω) ∧ (∀ᵐ ω ∂P, Y 0 ω + Y 1 ω = 1) ∧
    (∃ U : ℝ → ℝ, pdf.IsUniform U (Ioo (0 : ℝ) 1) P volume ∧
      IdentDistrib (fun ω i => Y i ω)
        (fun ω i => sInf {x : ℝ | U ω ≤ cdf (P.map (Y i)) x}) P P) ∧
    ∫ ω, Y 0 ω ∂P = 1 / 2 ∧ ∫ ω, max (Y 0 ω - 1 / 2) 0 ∂P ≤ 1 / 4 := by
  have hX_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω := fun i => ae_of_all _ fun ω => by
    fin_cases i
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hX_memLp : ∀ i, MemLp (X i) 2 P := fun i => by
    fin_cases i
    · exact (memLp_const (1 : ℝ)).indicator measurableSet_Iic.nullMeasurableSet
    · exact (memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet
  have hX_sum : ∀ᵐ ω ∂P, ∑ i, X i ω = (fun _ => (1 : ℝ)) ω := ae_of_all _ fun ω => by
    have h0 : X 0 ω = (Iic (1 / 2 : ℝ)).indicator (fun _ => 1) ω := rfl
    have h1 : X 1 ω = (Ioi (1 / 2 : ℝ)).indicator (fun _ => 1) ω := rfl
    rw [Fin.sum_univ_two, h0, h1]
    by_cases h : ω ≤ 1 / 2
    · rw [indicator_of_mem (mem_Iic.2 h),
        indicator_of_notMem (show ω ∉ Ioi (1 / 2 : ℝ) from not_lt.2 h), add_zero]
    · rw [indicator_of_notMem (show ω ∉ Iic (1 / 2 : ℝ) from h),
        indicator_of_mem (show ω ∈ Ioi (1 / 2 : ℝ) from lt_of_not_ge h), zero_add]
  obtain ⟨Y, hY_nonneg, -, hY_sum, hU, hcx⟩ := comonotonicImprovement P isAtomless_P 2
    (fun _ => 1) X (ae_of_all _ fun _ => zero_le_one) (memLp_const 1) hX_nonneg hX_memLp hX_sum
  have hX0 : X 0 = (Iic (1 / 2 : ℝ)).indicator fun _ => 1 := rfl
  have hstop : (fun ω => max (X 0 ω - 1 / 2) 0) = (Iic (1 / 2 : ℝ)).indicator fun _ => 1 / 2 := by
    funext ω
    by_cases h : ω ∈ Iic (1 / 2 : ℝ)
    · rw [hX0, indicator_of_mem h, indicator_of_mem h]
      norm_num
    · rw [hX0, indicator_of_notMem h, indicator_of_notMem h]
      norm_num
  refine ⟨Y, hY_nonneg, hY_sum.mono fun ω h => by simpa [Fin.sum_univ_two] using h, hU, ?_, ?_⟩
  · rw [(hcx 0).1, hX0, integral_indicator_const _ measurableSet_Iic, measureReal_Iic_half]
    norm_num
  · refine ((hcx 0).2 (1 / 2) (by norm_num)).trans_eq ?_
    rw [hstop, integral_indicator_const _ measurableSet_Iic, measureReal_Iic_half]
    norm_num

end MathlibExtTest.ComonotonicImprovement
