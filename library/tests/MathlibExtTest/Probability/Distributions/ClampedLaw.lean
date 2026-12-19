/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.ClampedLaw

/-!
# Tests for laws clamped to an interval

The clamping map `x ↦ max a (min b x)` is evaluated directly on points, and the results of
`MathlibExt.Probability.Distributions.ClampedLaw` are checked on a point mass at `7` clamped to
`[1, 5]` (all mass moves to `5`), on Lebesgue measure on `[0, 3]` clamped to `[1, 2]` (mass `1`
at each end, where the original law has none, and mass `1` inside), and on the normal law
`N(1, 1)` clamped to `[1, 5]` (mass `1 / 2` at `1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.Distributions.ClampedLaw

example : max (1 : ℝ) (min 5 0) = 1 := by norm_num
example : max (1 : ℝ) (min 5 3) = 3 := by norm_num
example : max (1 : ℝ) (min 5 7) = 5 := by norm_num

example : (Measure.dirac (7 : ℝ)).map (fun x => max 1 (min 5 x)) {5} = 1 := by
  rw [Measure.map_max_min_singleton_right _ (by norm_num),
    Measure.dirac_apply_of_mem (by norm_num : (7 : ℝ) ∈ Ici 5)]

example : (Measure.dirac (7 : ℝ)).map (fun x => max 1 (min 5 x)) {1} = 0 := by
  rw [Measure.map_max_min_singleton_left _ (by norm_num)]
  simp

example : (Measure.dirac (7 : ℝ)).map (fun x => max 1 (min 5 x)) =
    (Measure.dirac (7 : ℝ)) (Iic 1) • Measure.dirac 1 +
      (Measure.dirac (7 : ℝ)).restrict (Ioo 1 5) +
      (Measure.dirac (7 : ℝ)) (Ici 5) • Measure.dirac 5 :=
  Measure.map_max_min_eq _ (by norm_num)

example : (Measure.dirac (7 : ℝ)).map (fun x => max 1 (min 5 x)) (Icc 1 5)ᶜ = 0 :=
  Measure.map_max_min_compl_Icc _ (by norm_num)

example : (Measure.dirac (7 : ℝ)) (Icc 1 5)ᶜ = 1 :=
  Measure.dirac_apply_of_mem (by norm_num : (7 : ℝ) ∈ (Icc 1 5)ᶜ)

/-- Lebesgue measure on `[0, 3]`. -/
noncomputable def leb03 : Measure ℝ := volume.restrict (Icc 0 3)

example : leb03.map (fun x => max 1 (min 2 x)) {1} = 1 := by
  rw [Measure.map_max_min_singleton_left _ (by norm_num), leb03,
    Measure.restrict_apply measurableSet_Iic]
  have hs : Iic (1 : ℝ) ∩ Icc 0 3 = Icc 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h0, -⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h1, h0, by linarith⟩
  rw [hs, Real.volume_Icc]
  norm_num

example : leb03.map (fun x => max 1 (min 2 x)) {2} = 1 := by
  rw [Measure.map_max_min_singleton_right _ (by norm_num), leb03,
    Measure.restrict_apply measurableSet_Ici]
  have hs : Ici (2 : ℝ) ∩ Icc 0 3 = Icc 2 3 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h2, -, h3⟩
      exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h2, by linarith, h3⟩
  rw [hs, Real.volume_Icc]
  norm_num

example : leb03 {1} = 0 := by
  rw [leb03, Measure.restrict_apply (measurableSet_singleton 1)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)

example : leb03.map (fun x => max 1 (min 2 x)) (Ioo 1 2) = 1 := by
  rw [Measure.map_max_min_of_subset_Ioo _ (by norm_num) measurableSet_Ioo subset_rfl, leb03,
    Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (by norm_num) (by norm_num))), Real.volume_Ioo]
  norm_num

example : leb03.map (fun x => max 1 (min 2 x)) (Icc 1 2)ᶜ = 0 :=
  Measure.map_max_min_compl_Icc _ (by norm_num)

example : gaussianReal 1 1 (Iic 1) = 1 / 2 :=
  gaussianReal_Iic_mean_eq_half 1 one_ne_zero

example : gaussianReal 0 4 (Iic 0) = 1 / 2 :=
  gaussianReal_Iic_mean_eq_half 0 (by norm_num)

example : (gaussianReal 1 1).map (fun x => max 1 (min 5 x)) {1} = 1 / 2 :=
  gaussianReal_map_max_min_singleton_left_of_eq one_ne_zero (by norm_num)

example : gaussianReal 1 1 {1} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 1) (v := 1) one_ne_zero
  exact measure_singleton 1

end MathlibExtTest.Probability.Distributions.ClampedLaw
