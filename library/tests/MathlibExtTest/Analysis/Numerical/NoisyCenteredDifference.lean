/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.NoisyCenteredDifference
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Tests for the best step of a centered difference with noisy values

* A noise model with `n = 1` and `σ² = 1`: two independent fair signs on `Bool × Bool`.
* The quadratic `y²` with this noise: the centered quotient has no error, the mean squared error
  is `1 / (2h²)`, and the bound with `M₃ = 0` is smallest at the largest allowed step.
* `M₃ = 6`, `σ² = 1`, `n = 9`: the bound is `h⁴ + 1/(18h²)`, `19/18` at `h = 1`; its least value
  is attained at `h = (1/36)^{1/6}`, and `h* ≤ 1`.
* `M₃ = 6`, `σ² = 1`, `n = 1` with the noise model: the cubic `y³` with the step `h*` has mean
  squared error at most the least value, and for every step its error equals the bound.
-/

open MeasureTheory Set

namespace MetaMathlibExt.NoisyCenteredDifference

/-! ### A noise model -/

-- Two independent fair signs: the uniform probability on `Bool × Bool`.
private noncomputable def signs : Measure (Bool × Bool) := (4⁻¹ : ENNReal) • Measure.count

private instance : IsProbabilityMeasure signs :=
  ⟨by simp [signs, Measure.count_univ]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

-- The sign `±1` of a Boolean.
private def pm (b : Bool) : ℝ := if b then 1 else -1

-- The noises of the values at `x + h` and `x - h`: the two signs.
private def noise (k : Fin 1 × Bool) (ω : Bool × Bool) : ℝ := if k.2 then pm ω.1 else pm ω.2

-- Integrals against `signs` are averages over the four points.
private theorem integral_signs (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂signs =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  simp only [signs, integral_smul_measure, integral_count, Fintype.sum_prod_type,
    Fintype.sum_bool]
  norm_num
  ring

-- The noise model satisfies all the hypotheses, with `σ² = 1`.
private theorem noise_spec :
    (∀ k, MemLp (noise k) 2 signs) ∧ (∀ k, ∫ ω, noise k ω ∂signs = 0) ∧
    (∀ k, ∫ ω, noise k ω ^ 2 ∂signs = 1) ∧
    (∀ k l, k ≠ l → ∫ ω, noise k ω * noise l ω ∂signs = 0) := by
  refine ⟨fun k ↦ MemLp.of_discrete, fun k ↦ ?_, fun k ↦ ?_, fun k l hkl ↦ ?_⟩
  · rw [integral_signs]
    obtain ⟨i, b⟩ := k
    cases b <;> simp [noise, pm]
  · rw [integral_signs]
    obtain ⟨i, b⟩ := k
    cases b <;> norm_num [noise, pm]
  · rw [integral_signs]
    obtain ⟨i, b⟩ := k
    obtain ⟨j, c⟩ := l
    have hij : i = j := Subsingleton.elim i j
    subst hij
    have hbc : b ≠ c := fun h ↦ hkl (by rw [h])
    cases b <;> cases c <;> simp_all [noise, pm]

/-! ### The mean squared error -/

-- The quadratic `y²`: its derivative and its third derivative.
private theorem square_derivs :
    deriv (fun y : ℝ ↦ y ^ 2) = (fun y ↦ 2 * y) ∧
      ∀ y, iteratedDeriv 3 (fun y : ℝ ↦ y ^ 2) y = 0 := by
  have d1 : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := funext fun y ↦ by simp
  have d2 : deriv (fun y : ℝ ↦ 2 * y) = fun _ ↦ 2 := funext fun y ↦ by simp
  refine ⟨d1, fun y ↦ ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, d1, d2]
  simp

-- The quadratic with the noise model: the error is `1 / (2h²)`.
example (x h : ℝ) (hh : h ≠ 0) :
    ∫ ω, (estimate (fun y ↦ y ^ 2) x h noise ω - 2 * x) ^ 2 ∂signs = 1 / (2 * h ^ 2) := by
  obtain ⟨hL, hm, hv, hc⟩ := noise_spec
  rw [(integral_sq_estimate_sub one_pos hL hm hv hc).1 _ x h (2 * x) hh, centeredDifference]
  field_simp
  ring

-- The quadratic satisfies the hypotheses with `M₃ = 0`, and the bound `1 / (2h²)` is smallest at
-- the largest allowed step.
example (x h₀ h : ℝ) (hh : 0 < h) (hhh : h ≤ h₀) :
    ∫ ω, (estimate (fun y ↦ y ^ 2) x h noise ω - deriv (fun y ↦ y ^ 2) x) ^ 2 ∂signs ≤
      errorBound 0 1 1 h ∧ errorBound 0 1 1 h₀ ≤ errorBound 0 1 1 h := by
  obtain ⟨hL, hm, hv, hc⟩ := noise_spec
  refine ⟨(integral_sq_estimate_sub one_pos hL hm hv hc).2 (fun y ↦ y ^ 2) x h₀ 0
    (contDiff_id.pow 2).contDiffOn (fun y _ ↦ by rw [square_derivs.2]; simp) h hh hhh, ?_⟩
  have e : ∀ t : ℝ, errorBound 0 1 1 t = 1 / (2 * t ^ 2) := fun t ↦ by simp [errorBound]
  rw [e, e]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-! ### The best step -/

-- `M₃ = 6`, `σ² = 1`, `n = 9`: the bound is `h⁴ + 1/(18 h²)`, equal to `19/18` at `h = 1`.
example (h : ℝ) : errorBound 6 1 9 h = h ^ 4 + 1 / (18 * h ^ 2) := by
  simp only [errorBound]
  push_cast
  ring

-- The least value is at most `19/18`, it is attained at `h = (1/36)^{1/6}`, and `h* ≤ 1`.
example : 3 ^ (1 / 3 : ℝ) / 4 * (6 * 1) ^ (2 / 3 : ℝ) * ((9 : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) ≤ 19 / 18 ∧
    errorBound 6 1 9 ((1 / 36 : ℝ) ^ (1 / 6 : ℝ)) =
      3 ^ (1 / 3 : ℝ) / 4 * (6 * 1) ^ (2 / 3 : ℝ) * ((9 : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) ∧
    (9 * 1 / ((9 : ℕ) * 6 ^ 2) : ℝ) ^ (1 / 6 : ℝ) ≤ 1 := by
  have h := best_step (Ω := Unit) (M₃ := 6) (σ2 := 1) (n := 9) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨?_, (h.1 _ (by positivity)).2.2 ?_, (h.2.1 1 one_pos).2 (by norm_num)⟩
  · have := (h.1 1 one_pos).1
    rwa [show errorBound 6 1 9 1 = 19 / 18 by norm_num [errorBound]] at this
  · norm_num

-- `M₃ = 6`, `σ² = 1`, `n = 1` with the noise model: the cubic `y³` with the step `h*` has mean
-- squared error at most the least value, and for every step its error equals the bound.
example (h : ℝ) (hh : 0 < h) :
    ∫ ω, (estimate (fun y ↦ 6 * (y - 0) ^ 3 / 6) 0 ((9 * 1 / ((1 : ℕ) * 6 ^ 2)) ^ (1 / 6 : ℝ))
        noise ω - deriv (fun y ↦ 6 * (y - 0) ^ 3 / 6) 0) ^ 2 ∂signs ≤
      3 ^ (1 / 3 : ℝ) / 4 * (6 * 1) ^ (2 / 3 : ℝ) * ((1 : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) ∧
    ∫ ω, (estimate (fun y ↦ 6 * (y - 0) ^ 3 / 6) 0 h noise ω -
        deriv (fun y ↦ 6 * (y - 0) ^ 3 / 6) 0) ^ 2 ∂signs = errorBound 6 1 1 h := by
  obtain ⟨hL, hm, hv, hc⟩ := noise_spec
  have hb := best_step (Ω := Bool × Bool) (M₃ := 6) (σ2 := 1) (n := 1) (by norm_num) one_pos
    one_pos
  obtain ⟨hG, hG3, -, hGerr⟩ := hb.2.2.2 0
  refine ⟨hb.2.2.1 signs noise hL hm hv hc _ 0 1 hG.contDiffOn
    (fun y _ ↦ by rw [hG3]; norm_num) ((hb.2.1 1 one_pos).2 (by norm_num)), ?_⟩
  exact (hGerr signs noise hL hm hv hc h hh).1

end MetaMathlibExt.NoisyCenteredDifference
