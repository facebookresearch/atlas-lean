/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Function.LpPowerSums

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

-- Below exponent one the multiplicative constant is one, even for infinite lower integrals.
example (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) (2⁻¹ : ℝ≥0∞) μ ^ (1 / 2 : ℝ) ≤
      eLpNorm f (2⁻¹ : ℝ≥0∞) μ ^ (1 / 2 : ℝ) +
      eLpNorm g (2⁻¹ : ℝ≥0∞) μ ^ (1 / 2 : ℝ) := by
  have h := eLpNorm_add_rpow_le_two_rpow_max (p := 1 / 2) (by norm_num) hf hg
  norm_num at h
  exact h

-- The finite L² version has a real-valued right hand side with the elementary constant four.
example (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    lpNorm (f + g) 2 μ ^ 2 ≤ 4 * (lpNorm f 2 μ ^ 2 + lpNorm g 2 μ ^ 2) := by
  have h := MemLp.lpNorm_add_rpow_le_two_rpow (p := 2) (by norm_num) hf hg
  norm_num at h
  exact h

-- The sets can actually intersect: only their intersection's measure must vanish.
example {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : μ (s ∩ t) = 0) :
    eLpNorm (s.indicator (fun _ ↦ (2 : ℝ)) + t.indicator (fun _ ↦ (-3 : ℝ))) 1 μ =
      eLpNorm (s.indicator (fun _ ↦ (2 : ℝ))) 1 μ +
        eLpNorm (t.indicator (fun _ ↦ (-3 : ℝ))) 1 μ := by
  have hd : ∀ᵐ x ∂μ, s.indicator (fun _ ↦ (2 : ℝ)) x = 0 ∨
      t.indicator (fun _ ↦ (-3 : ℝ)) x = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hst] with x hx
    by_cases hxs : x ∈ s
    · exact Or.inr (indicator_of_notMem (fun hxt ↦ hx ⟨hxs, hxt⟩) _)
    · exact Or.inl (indicator_of_notMem hxs _)
  simpa using eLpNorm_add_rpow_eq_of_ae_disjoint (p := 1) one_ne_zero
    (stronglyMeasurable_const.indicator hs).aestronglyMeasurable
    (stronglyMeasurable_const.indicator ht).aestronglyMeasurable hd
