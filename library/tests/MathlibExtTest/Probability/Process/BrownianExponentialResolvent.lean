/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianExponentialResolvent
import MathlibExt.Probability.BrownianMotionExistence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # Tests for exponential resolvents of Brownian additive functionals -/

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal Topology

namespace MathlibExtTest.Probability.BrownianExponentialResolvent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- The payoff at the initial time is evaluated at the starting position, not at zero.
example (hB : IsBrownianReal B P) (f V : ℝ → ℝ) (x : ℝ) :
    brownianDampedExpectation P B V f x 0 = f x := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  calc
    _ = ∫ _ : Ω, f x ∂P := by
      apply integral_congr_ae
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
      simp [brownianAdditiveFunctional, hω]
    _ = _ := by simp

-- Constant killing adds to the discount: V=3, α=2, f=-5 gives -5/(2+3)=-1.
example (hB : IsBrownianReal B P) (x : ℝ) :
    brownianExponentialResolvent P B (fun _ ↦ 3) (fun _ ↦ -5) 2 x = -1 := by
  obtain ⟨_, _, _, _, hswap, _⟩ := hB.exponentialResolvent_eq_integral
    (V := fun _ ↦ 3) (f := fun _ ↦ -5) measurable_const (by intro; norm_num)
    (fun K _ ↦ ⟨3, by rintro _ ⟨_, _, rfl⟩; rfl⟩) measurable_const
    ⟨5, by rintro _ ⟨_, rfl⟩; norm_num⟩ x (α := 2) (by norm_num)
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [hswap]
  have he (ω : Ω) : (∫ t in Ioi (0 : ℝ),
      exp (-2 * t - brownianAdditiveFunctional B (fun _ ↦ 3) x t.toNNReal ω) * -5) = -1 := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), exp (-5 * t) * -5 := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simp only [brownianAdditiveFunctional, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul, Real.coe_toNNReal t (le_of_lt ht)]
        ring_nf
      _ = _ := by
        rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num : (-5 : ℝ) < 0)]
        norm_num
  simp only [he, integral_const, probReal_univ, one_smul]

-- This nonnegative potential is unbounded and jumps at zero. Its accumulated value is
-- nevertheless continuous along almost every Brownian path. The signed reward jumps there too.
private noncomputable def V (x : ℝ) : ℝ := if 0 ≤ x then x + 1 else 0
private noncomputable def f (x : ℝ) : ℝ := if x < 0 then -1 else 1

example : ∃ (P : Measure (ℝ≥0 → ℝ)) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ), IsBrownianReal B P ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ brownianAdditiveFunctional B V 7 t ω) ∧
      Monotone (fun t ↦ brownianAdditiveFunctional B V 7 t ω)) ∧
      |brownianExponentialResolvent P B V f 2 7| ≤ 1 / 2 := by
  obtain ⟨P, B, hB⟩ := exists_isBrownianReal
  have hV : Measurable V :=
    (measurable_id.add measurable_const).ite measurableSet_Ici measurable_const
  have hnn (y : ℝ) : 0 ≤ V y := by unfold V; split <;> linarith
  have hloc (K : Set ℝ) (hK : IsCompact K) : BddAbove (V '' K) := by
    obtain ⟨C, hC⟩ := hK.bddAbove
    refine ⟨max (C + 1) 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := hC hy
    unfold V; split <;> grind
  have hf : Measurable f := measurable_const.ite measurableSet_Iio measurable_const
  have he (y : ℝ) : |f y| = 1 := by unfold f; split <;> norm_num
  have hb : BddAbove (range fun y ↦ |f y|) := ⟨1, by rintro _ ⟨y, rfl⟩; exact (he y).le⟩
  obtain ⟨hreg, _, _, _, _, hbound⟩ := hB.exponentialResolvent_eq_integral
    hV hnn hloc hf hb 7 (α := 2) (by norm_num)
  exact ⟨P, B, hB, hreg, by simpa only [he, ciSup_const] using hbound⟩

end MathlibExtTest.Probability.BrownianExponentialResolvent
