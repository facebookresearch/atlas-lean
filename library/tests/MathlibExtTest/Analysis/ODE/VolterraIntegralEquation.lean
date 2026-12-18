/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.ODE.VolterraIntegralEquation

/-!
# Tests for the nonlinear Volterra equation

* With the zero kernel, the free term solves the equation on every interval that contains `0` and
  on which it is continuous with values in `V`.
* With the parameter as the free term and the kernel `K(s, y, c) = y`, the equation is
  `x(t) = c + ∫₀ᵗ x(s) ds`, and `t ↦ c exp(t)` solves it on `ℝ`, with values in `[0, ∞)` when
  `c ≥ 0`.
* A solution on an interval solves the equation on every smaller interval containing `0`.
* At a negative time the oriented integral is minus the integral from that time to `0`.
* No set that misses `0` carries a solution.
-/

namespace MathlibExtTest.Analysis.ODE.VolterraIntegralEquation

open Set MeasureTheory MathlibExt.Analysis.ODE

variable {E Λ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- With the zero kernel, the free term is the solution. -/
theorem isVolterraIntegralSolution_zero_kernel {k : ℝ → Λ → E} {V : Set E} {p : Λ} {J : Set ℝ}
    (h0 : 0 ∈ J) (hJ : J.OrdConnected) (hc : ContinuousOn (fun t ↦ k t p) J)
    (hV : MapsTo (fun t ↦ k t p) J V) :
    IsVolterraIntegralSolution k 0 V p J (fun t ↦ k t p) :=
  ⟨h0, hJ, hc, hV, fun t _ ↦ ⟨by simp, by simp⟩⟩

/- `t ↦ c exp(t)` solves `x(t) = c + ∫₀ᵗ x(s) ds` on `ℝ`, with values in `[0, ∞)` when
`c ≥ 0`. -/
theorem isVolterraIntegralSolution_mul_exp {c : ℝ} (hc : 0 ≤ c) :
    IsVolterraIntegralSolution (fun _ c ↦ c) (fun _ y _ ↦ y) (Ici 0) c univ
      (fun t ↦ c * Real.exp t) := by
  refine ⟨mem_univ 0, ordConnected_univ, (continuous_const.mul Real.continuous_exp).continuousOn,
    fun t _ ↦ mul_nonneg hc (Real.exp_pos t).le, fun t _ ↦ ⟨?_, ?_⟩⟩
  · exact (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 t
  · rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
    ring

/- A solution on an interval solves the equation on every smaller interval containing `0`. -/
theorem IsVolterraIntegralSolution.mono {k : ℝ → Λ → E} {K : ℝ → E → Λ → E} {V : Set E} {p : Λ}
    {J J' : Set ℝ} {x : ℝ → E} (h : IsVolterraIntegralSolution k K V p J x) (hJ' : J' ⊆ J)
    (h0 : 0 ∈ J') (hJ'c : J'.OrdConnected) : IsVolterraIntegralSolution k K V p J' x :=
  ⟨h0, hJ'c, h.2.2.1.mono hJ', h.2.2.2.1.mono_left hJ', fun t ht ↦ h.2.2.2.2 t (hJ' ht)⟩

/- At a negative time, the oriented integral is minus the integral from that time to `0`. -/
theorem IsVolterraIntegralSolution.eq_sub_integral {k : ℝ → Λ → E} {K : ℝ → E → Λ → E}
    {V : Set E} {p : Λ} {J : Set ℝ} {x : ℝ → E} (h : IsVolterraIntegralSolution k K V p J x)
    {t : ℝ} (ht : t ∈ J) : x t = k t p - ∫ s in t..(0 : ℝ), K s (x s) p := by
  rw [(h.2.2.2.2 t ht).2, intervalIntegral.integral_symm, sub_eq_add_neg]

/- No set that misses `0` carries a solution. -/
theorem not_isVolterraIntegralSolution_of_notMem {k : ℝ → Λ → E} {K : ℝ → E → Λ → E}
    {V : Set E} {p : Λ} {J : Set ℝ} {x : ℝ → E} (h0 : (0 : ℝ) ∉ J) :
    ¬ IsVolterraIntegralSolution k K V p J x :=
  fun h ↦ h0 h.1

end MathlibExtTest.Analysis.ODE.VolterraIntegralEquation
