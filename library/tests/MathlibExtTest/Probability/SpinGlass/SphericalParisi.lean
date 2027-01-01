/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SpinGlass.SphericalParisi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Checks for step distributions and the spherical Parisi functional -/

open MathlibExt.Probability.SpinGlass
open scoped unitInterval

-- Two leading zero heights and a repeated terminal breakpoint: the mass is all at one.
example : IsParisiPresentation (fun t => if t = 1 then 1 else 0) 2
    (fun i => if i < 2 then 0 else 1) (fun i => if i < 2 then 0 else 1) := by
  refine ⟨?_, by simp, ?_⟩
  · unfold MathlibExt.Probability.SherringtonKirkpatrick.IsParisiParameter
    norm_num
    constructor <;> intro i hi <;> interval_cases i <;> norm_num
  · intro i hi t h₀ h₁
    interval_cases i <;> norm_num at h₀ h₁ ⊢
    · exact absurd h₁ (not_lt.mpr h₀)
    · intro ht
      subst t
      norm_num at h₁
    · exact absurd h₁ (not_lt.mpr h₀)

-- At b = 1, the zero-weight interval contributes 2 before division by 2, not zero.
example : 1 ∈ sphericalParisiValues (fun t => t ^ 2) 2
    (fun i => if i < 2 then 0 else 1) (fun i => if i < 2 then 0 else 1) := by
  refine ⟨1, ?_, ?_⟩ <;>
    norm_num [Finset.sum_Icc_succ_top, deriv_pow, Real.log_one]

-- A nonzero interval weight: at b = 3 the two logarithms cancel.
example : (1 / 2 : ℝ) ∈ sphericalParisiValues (fun t => t ^ 2) 1
    (fun i => if i = 0 then 0 else 1) (fun i => if i < 2 then 0 else 1) := by
  refine ⟨3, ?_, ?_⟩ <;> norm_num [deriv_pow]

-- The zero mixture gives zero on any representable distribution, whichever triple is chosen.
example (x : {f : I → ℝ // ∃ t : ℕ × (ℕ → ℝ) × (ℕ → ℝ),
    IsParisiPresentation f t.1 t.2.1 t.2.2}) :
    sphericalMixedPSpinParisiFunctional ⟨0, by simp⟩ x = 0 := by
  unfold sphericalMixedPSpinParisiFunctional
  generalize x.property.choose = t
  obtain ⟨k, m, q⟩ := t
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨1, ?_, ?_⟩ <;> simp
  · rintro _ ⟨b, hb, rfl⟩
    simp at hb ⊢
    have h := Real.log_le_sub_one_of_pos hb
    simp
    linarith
