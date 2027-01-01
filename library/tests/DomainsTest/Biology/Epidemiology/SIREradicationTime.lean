/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SIREradicationTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Tests for the SIR eradication-time problem. -/

namespace SIREradicationTimeTest

open Set Domains.Biology.Epidemiology.SIREradicationTime

/-- No vaccination is an admissible rate. -/
example : IsAdmissible fun _ => (0 : ℝ) :=
  ⟨measurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

/-- Maximal vaccination is an admissible rate. -/
example : IsAdmissible fun _ => (1 : ℝ) :=
  ⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩

/-- The eradication time is nonnegative, for every control and initial datum. -/
example (P : Params) (r : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ eradicationTime P r p :=
  Real.sInf_nonneg fun _ ht => ht.1.le

/-- The value function is nonnegative. -/
example (P : Params) (p : ℝ × ℝ) : 0 ≤ valueFunction P p := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨r, -, rfl⟩
  exact Real.sInf_nonneg fun _ ht => ht.1.le

/-- At the zero gradient the left side of the equation is `0`, so the equation reads `0 = 1`. -/
example (P : Params) (p : ℝ × ℝ) (v : ℝ) : hamiltonian P p v 0 = -1 := by
  simp [hamiltonian]

/-- With gradient `(a, b)` the equation reads `β x y a + x a⁺ + (γ - β x) y b = 1`. -/
example (P : Params) (x y v a b : ℝ) :
    hamiltonian P (x, y) v (a • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      P.β * x * y * a + x * max a 0 + (P.γ - P.β * x) * y * b - 1 := by
  simp [hamiltonian]

/-- The open quarter-plane lies in the closed one. -/
example (P : Params) : openDomain P ⊆ domain P :=
  prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self

/-- On the axis `x = 0`, `(0, y e^{-γ t})` solves the integrated system for every control. -/
example (P : Params) (r : ℝ → ℝ) (y : ℝ) :
    IsSolution P r 0 y (fun t => (0, y * Real.exp (-(P.γ * t)))) := by
  refine ⟨by fun_prop, fun t _ => ⟨by simp, ?_⟩⟩
  simp only [mul_zero, zero_mul, zero_sub]
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s => y * Real.exp (-(P.γ * s)))
      (-(P.γ * (y * Real.exp (-(P.γ * s))))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -(P.γ * s)) (-P.γ) s := by
      have h := (hasDerivAt_id s).const_mul (-P.γ)
      simp only [id, mul_one] at h
      convert h using 1
      funext u; ring
    convert h1.exp.const_mul y using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- When the trajectory never returns to `μ`, the eradication time is `0` (`sInf ∅ = 0`). -/
example (P : Params) (r : ℝ → ℝ) (p : ℝ × ℝ)
    (h : ∀ t, 0 < t → (trajectory P r p.1 p.2 t).2 ≠ P.μ) : eradicationTime P r p = 0 := by
  have : {t : ℝ | 0 < t ∧ (trajectory P r p.1 p.2 t).2 = P.μ} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun t ht => h t ht.1 ht.2
  simp [eradicationTime, this]

end SIREradicationTimeTest
