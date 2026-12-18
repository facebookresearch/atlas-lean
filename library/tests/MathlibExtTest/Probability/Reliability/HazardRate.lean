/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Reliability.HazardRate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests of the survival function of a lifetime with a given hazard rate: an exponential lifetime
built from a constant hazard rate, the degenerate interval `b = T`, and a negative hazard rate,
which no random variable has; and, for a constant hazard rate from a time `T` on, the exponential
law of mean `1` itself, its survival function and its density. -/

open MeasureTheory ProbabilityTheory Set

-- A constant hazard rate `2` from time `1` on `[1, 3]`: the lifetime built from an exponential
-- variable survives to `t ∈ [1, 3]` with probability `exp (-2 (t - 1))`.
example : ∃ τ : ℝ → ℝ, Measurable τ ∧
    ∀ t ∈ Icc (1 : ℝ) 3, (expMeasure 1).real {E | t < τ E} = Real.exp (-(2 * (t - 1))) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  obtain ⟨τ, hτ, hhaz⟩ := exists_measurable_hazard (hazard := fun _ => 2) (b := 1) (T := 3)
    (by norm_num) (fun _ _ => zero_le_two) intervalIntegrable_const
  refine ⟨τ, hτ, fun t ht => ?_⟩
  rw [measureReal_lt_eq_exp_of_hazard hτ (by norm_num) intervalIntegrable_const hhaz t ht,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

-- On the degenerate interval `b = T` the hypothesis only says that there is no mass at or
-- before `b`, and the conclusion that the lifetime survives `b` almost surely.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ}
    (hτ : Measurable τ) (h0 : μ.real {ω | τ ω ≤ 0} = 0) : μ.real {ω | 0 < τ ω} = 1 := by
  have h := measureReal_lt_eq_exp_of_hazard (hazard := fun _ => (5 : ℝ)) hτ le_rfl
    intervalIntegrable_const (fun t ht => by
      rw [show t = 0 from le_antisymm ht.2 ht.1, h0, intervalIntegral.integral_same]) 0
    ⟨le_rfl, le_rfl⟩
  simpa using h

-- No random variable has the negative hazard rate `-1` on `[0, 1]`: it would survive to time `1`
-- with probability `e > 1`.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ}
    (hτ : Measurable τ) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1,
      μ.real {ω | τ ω ≤ t} = ∫ u in (0 : ℝ)..t, (-1 : ℝ) * μ.real {ω | u < τ ω} := by
  intro hhaz
  have h := measureReal_lt_eq_exp_of_hazard (hazard := fun _ => (-1 : ℝ)) hτ zero_le_one
    intervalIntegrable_const hhaz 1 ⟨zero_le_one, le_rfl⟩
  rw [intervalIntegral.integral_const] at h
  norm_num at h
  have h1 : μ.real {ω | 1 < τ ω} ≤ 1 := measureReal_le_one
  linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]

-- An exponential variable `E` of mean `1` has the constant hazard rate `1` from time `0`:
-- `P(E ≤ t) = 1 - e^{-t} = ∫ u in 0..t, e^{-u}` for every `t ≥ 0`.
private theorem expMeasure_hazard_one :
    ∀ t, (0 : ℝ) ≤ t → (expMeasure 1).real {E | E ≤ t} =
      ∫ u in (0 : ℝ)..t, 1 * (expMeasure 1).real {E | u < E} := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hcdf : ∀ x, 0 ≤ x → (expMeasure 1).real {E | E ≤ x} = 1 - Real.exp (-x) := by
    intro x hx
    rw [show {E : ℝ | E ≤ x} = Iic x from rfl, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
    simp [hx]
  intro t ht
  rw [hcdf t ht, intervalIntegral.integral_congr (g := fun u => Real.exp (-u))]
  · rw [intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp, neg_zero,
      Real.exp_zero]
  · intro u hu
    rw [uIcc_of_le ht] at hu
    have hset : {E : ℝ | u < E} = {E | E ≤ u}ᶜ := by
      ext E
      simp
    simp only [one_mul]
    rw [hset, probReal_compl_eq_one_sub (s := {E : ℝ | E ≤ u}) measurableSet_Iic, hcdf u hu.1]
    ring

-- The survival function of an exponential variable of mean `1`: `P(E > 2) = e^{-2}`.
example : (expMeasure 1).real {E | (2 : ℝ) < E} = Real.exp (-2) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  refine (measureReal_lt_eq_exp_of_constant_hazard (τ := fun E : ℝ => E) measurable_id'
    expMeasure_hazard_one 2 zero_le_two).trans ?_
  norm_num

-- Its distribution function has derivative `P(E > 1) = e^{-1}` at `1`, the exponential density.
example : HasDerivAt (fun s => (expMeasure 1).real {E : ℝ | E ≤ s}) (Real.exp (-1)) 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hS : (expMeasure 1).real {E : ℝ | 1 < E} = Real.exp (-1) :=
    (measureReal_lt_eq_exp_of_constant_hazard (τ := fun E : ℝ => E) measurable_id'
      expMeasure_hazard_one 1 zero_le_one).trans (by norm_num)
  have h := hasDerivAt_measureReal_le_of_constant_hazard (τ := fun E : ℝ => E) measurable_id'
    expMeasure_hazard_one 1 one_pos
  convert h using 1
  change Real.exp (-1) = 1 * (expMeasure 1).real {E : ℝ | 1 < E}
  rw [hS, one_mul]

-- No random variable has the negative constant hazard rate `-1` from time `0`.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ}
    (hτ : Measurable τ) :
    ¬ ∀ t, (0 : ℝ) ≤ t → μ.real {ω | τ ω ≤ t} = ∫ u in (0 : ℝ)..t, (-1) * μ.real {ω | u < τ ω} := by
  intro hhaz
  have h := measureReal_lt_eq_exp_of_constant_hazard hτ hhaz 1 zero_le_one
  norm_num at h
  have h1 : μ.real {ω | 1 < τ ω} ≤ 1 := measureReal_le_one
  linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
