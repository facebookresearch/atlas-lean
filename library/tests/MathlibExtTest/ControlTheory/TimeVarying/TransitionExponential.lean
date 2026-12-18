/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.ControlTheory.TimeVarying.TransitionExponential

/-! # Tests for time-varying transition exponentials -/

open ControlTheory Filter Set
open scoped Matrix Matrix.Norms.Operator Topology

example : ¬ Commute (triangularGenerator 0) (triangularGenerator 1) ∧
    transition triangularFundamental 1 0 = !![1, 1; 0, Real.exp 1] ∧
    NormedSpace.exp (∫ u in (0 : ℝ)..1, triangularGenerator u) =
      !![1, (Real.exp 1 - 1) / 2; 0, Real.exp 1] ∧
    transition triangularFundamental 1 0 ≠
      NormedSpace.exp (∫ u in (0 : ℝ)..1, triangularGenerator u) :=
  ⟨triangularGenerator_not_commute, transition_triangular_one_zero,
    exp_integral_triangularGenerator, transition_triangular_ne_exp_integral⟩

example :
    NormedSpace.exp lowerShearGenerator * NormedSpace.exp upperShearGenerator =
        !![1, 1; 1, 2] ∧
      NormedSpace.exp upperShearGenerator * NormedSpace.exp lowerShearGenerator =
        !![2, 1; 1, 1] := exp_shear_products

-- Exercise the transition theorem with an explicit continuous switched trajectory.
example : ∃ X : ℝ → Matrix (Fin 2) (Fin 2) ℝ, X 0 = 1 ∧
    transition X 2 0 = !![1, 1; 1, 2] ∧
    transition X 2 0 ≠
      NormedSpace.exp upperShearGenerator * NormedSpace.exp lowerShearGenerator := by
  let Y₁ := fun u : ℝ => NormedSpace.exp (u • upperShearGenerator)
  let Y₂ := fun u : ℝ => NormedSpace.exp ((u - 1) • lowerShearGenerator) * Y₁ 1
  let X := fun u : ℝ =>
    NormedSpace.exp (max 0 (u - 1) • lowerShearGenerator) * Y₁ (min u 1)
  have h₀ : X 0 = 1 := by
    have hm : max (0 : ℝ) (0 - 1) = 0 := max_eq_left (by norm_num)
    have hn : min (0 : ℝ) 1 = 0 := min_eq_left (by norm_num)
    simp only [X, Y₁, hm, hn, zero_smul, NormedSpace.exp_zero, one_mul]
  let : Invertible (X 0) := by
    rw [h₀]
    exact ⟨1, one_mul _, mul_one _⟩
  refine ⟨X, h₀, transition_shear_segments X ?_ ?_ ?_⟩
  · have hY₁ : Continuous Y₁ :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have hleft : Continuous (fun u : ℝ => NormedSpace.exp (max 0 (u - 1) • lowerShearGenerator)) :=
      NormedSpace.exp_continuous.comp
        ((continuous_const.max (continuous_id.sub continuous_const)).smul continuous_const)
    exact (hleft.mul (hY₁.comp (continuous_id.min continuous_const))).continuousOn
  · intro u hu
    have hleft (v : ℝ) (hv : v < 1) : X v = Y₁ v := by
      simp [X, max_eq_left (sub_nonpos.mpr hv.le), min_eq_left hv.le, NormedSpace.exp_zero]
    have he : X =ᶠ[𝓝 u] Y₁ := by
      filter_upwards [Iio_mem_nhds hu.2] with v hv
      exact hleft v hv
    rw [hleft u hu.2]
    exact ((hasDerivAt_exp_smul_const' upperShearGenerator u).congr_of_eventuallyEq
      he).hasDerivWithinAt
  · intro u hu
    have hright : EqOn X Y₂ (Ici u) := by
      intro v hv
      have h1 : 1 ≤ v := hu.1.trans hv
      simp [X, Y₂, max_eq_right (sub_nonneg.mpr h1), min_eq_right h1]
    have hD : HasDerivAt (fun v : ℝ => NormedSpace.exp ((v - 1) • lowerShearGenerator))
        (lowerShearGenerator * NormedSpace.exp ((u - 1) • lowerShearGenerator)) u := by
      have h := (hasDerivAt_exp_smul_const' lowerShearGenerator (u - 1)).scomp u
        ((hasDerivAt_id u).sub_const 1)
      rw [one_smul] at h
      exact h
    have hD₂ : HasDerivAt Y₂ (lowerShearGenerator * Y₂ u) u := by
      change HasDerivAt (fun v => NormedSpace.exp ((v - 1) • lowerShearGenerator) * Y₁ 1)
        (lowerShearGenerator * (NormedSpace.exp ((u - 1) • lowerShearGenerator) * Y₁ 1)) u
      rw [← mul_assoc]
      exact hD.mul_const (Y₁ 1)
    rw [hright self_mem_Ici]
    exact hD₂.hasDerivWithinAt.congr_of_mem hright self_mem_Ici

-- A nonconstant family of multiples of one nonzero matrix commutes pairwise.
example : ∃ X : ℝ → Matrix (Fin 2) (Fin 2) ℝ, X 0 = 1 ∧
    transition X 1 0 = NormedSpace.exp (∫ u in (0 : ℝ)..1, u • upperShearGenerator) := by
  let A := fun u : ℝ => u • upperShearGenerator
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u => 1 + (u * u / 2) • upperShearGenerator
  have h₀ : X 0 = 1 := by norm_num [X]
  let : Invertible (X 0) := by
    rw [h₀]
    exact ⟨1, one_mul _, mul_one _⟩
  have hU : upperShearGenerator * upperShearGenerator = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [upperShearGenerator, Matrix.mul_fin_two]
  refine ⟨X, h₀, transition_eq_exp_integral_of_commute A X (by norm_num)
    (continuous_id.smul continuous_const) ?_ ?_⟩
  · intro u _ v _
    change (u • upperShearGenerator) * (v • upperShearGenerator) =
      (v • upperShearGenerator) * (u • upperShearGenerator)
    simp [hU]
  · intro u _
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hsq : HasDerivAt (fun v : ℝ => v * v / 2) u u := by
      convert (hid.mul hid).div_const (2 : ℝ) using 1
      ring
    have hm : A u * X u = A u := by simp [A, X, mul_add, hU]
    rw [hm]
    exact (hsq.smul_const upperShearGenerator).const_add 1
