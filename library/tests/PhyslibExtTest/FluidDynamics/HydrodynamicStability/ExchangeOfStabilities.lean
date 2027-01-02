/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.HydrodynamicStability.ExchangeOfStabilities
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the exchange of stabilities in Rayleigh–Bénard convection

## i. Overview

The theorem is applied to general modes. Explicit modes show that the definition can be satisfied:
between two stress-free plates there is, for every `a > 0`, `Pr > 0` and real `σ ≥ 0`, a mode for a
suitable `Ra > 0`, in particular a marginal one with `σ = 0`; and at `Ra = 0` there is a mode with
zero vertical velocity, for which both plates count as rigid and as stress-free.

## ii. Key results

This file contains examples, the private definition and lemmas they use, and axiom checks.

## iii. Table of contents

- A. Applications
- B. Explicit modes
-/

open Set FluidDynamics.HydrodynamicStability

namespace PhyslibExtTest.FluidDynamics.HydrodynamicStability.ExchangeOfStabilities

/-! ### A. Applications -/

section

variable {a Ra Pr : ℝ} {σ : ℂ} {W Θ : ℝ → ℂ}

/-- The growth rate of a mode with `Ra ≥ 0` is real. -/
example (h : RayleighBenardMode a Ra Pr σ W Θ) (hRa : 0 ≤ Ra) : σ.im = 0 :=
  h.exchange_of_stabilities hRa

/-- A mode with `Ra ≥ 0` and `σ.re = 0` is stationary. -/
example (h : RayleighBenardMode a Ra Pr σ W Θ) (hRa : 0 ≤ Ra) (hσ : σ.re = 0) : σ = 0 :=
  h.eq_zero_of_re_eq_zero hRa hσ

/-- There is no oscillating mode, that is, no mode with `σ.im ≠ 0`, when `Ra ≥ 0`. -/
example (hRa : 0 ≤ Ra) (hσ : σ.im ≠ 0) : ¬ RayleighBenardMode a Ra Pr σ W Θ :=
  fun h => hσ (h.exchange_of_stabilities hRa)

end

/-! ### B. Explicit modes -/

/-- The function `c * π ^ n * sin (π * z + n * π / 2)`, which is the derivative of order `n` of
`c * sin (π * z)`. -/
private noncomputable def sine (c : ℝ) (n : ℕ) (z : ℝ) : ℂ :=
  ((c * Real.pi ^ n * Real.sin (Real.pi * z + n * (Real.pi / 2)) : ℝ) : ℂ)

private lemma hasDerivAt_sine (c : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (sine c n) (sine c (n + 1) z) z := by
  have h1 : HasDerivAt (fun z => Real.pi * z + n * (Real.pi / 2)) Real.pi z := by
    simpa using ((hasDerivAt_id' z).const_mul Real.pi).add_const (n * (Real.pi / 2))
  refine HasDerivAt.ofReal_comp ((h1.sin.const_mul (c * Real.pi ^ n)).congr_deriv ?_)
  rw [show Real.pi * z + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2)
    = Real.pi * z + n * (Real.pi / 2) + Real.pi / 2 by push_cast; ring, Real.sin_add_pi_div_two]
  ring

private lemma iteratedDerivWithin_sine (c : ℝ) (n : ℕ) :
    ∀ z ∈ Icc (0 : ℝ) 1, iteratedDerivWithin n (sine c 0) (Icc 0 1) z = sine c n z := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro z hz
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih z hz)]
    exact (hasDerivAt_sine c n z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos z hz)

private lemma contDiff_sine (c : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (sine c 0) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))

private lemma sine_zero (c z : ℝ) : sine c 0 z = ((c * Real.sin (Real.pi * z) : ℝ) : ℂ) := by
  simp [sine]

private lemma sine_two (c z : ℝ) : sine c 2 z = -(Real.pi : ℂ) ^ 2 * sine c 0 z := by
  rw [sine, sine_zero, show Real.pi * z + ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi * z + Real.pi by
    push_cast; ring, Real.sin_add_pi]
  push_cast
  ring

private lemma sine_four (c z : ℝ) : sine c 4 z = (Real.pi : ℂ) ^ 4 * sine c 0 z := by
  rw [sine, sine_zero, show Real.pi * z + ((4 : ℕ) : ℝ) * (Real.pi / 2)
    = Real.pi * z + 2 * Real.pi by push_cast; ring, Real.sin_add_two_pi]
  push_cast
  ring

/-- If the coefficients `w` and `c` are not both zero and satisfy the two algebraic relations, then
`W = w * sin (π * z)` and `Θ = c * sin (π * z)` form a mode, and `W'' = 0` at both plates. -/
private lemma sine_mode {a Ra Pr s w c : ℝ} (ha : 0 < a) (hPr : 0 < Pr)
    (h1 : s / Pr * (-(Real.pi ^ 2 + a ^ 2) * w) = (Real.pi ^ 2 + a ^ 2) ^ 2 * w - Ra * a ^ 2 * c)
    (h2 : s * c = w - (Real.pi ^ 2 + a ^ 2) * c) (h0 : w ≠ 0 ∨ c ≠ 0) :
    RayleighBenardMode a Ra Pr s (sine w 0) (sine c 0) := by
  have e0 : ∀ c, sine c 0 0 = 0 := fun c => by simp [sine_zero]
  have e1 : ∀ c, sine c 0 1 = 0 := fun c => by simp [sine_zero]
  refine ⟨ha, hPr, (contDiff_sine w 4).contDiffOn, (contDiff_sine c 2).contDiffOn,
    fun z hz => ?_, fun z hz => ?_, e0 w, e1 w, e0 c, e1 c, Or.inr ?_, Or.inr ?_,
    ⟨1 / 2, by norm_num, ?_⟩⟩
  · rw [iteratedDerivWithin_sine w 2 z hz, iteratedDerivWithin_sine w 4 z hz, sine_two, sine_four,
      sine_zero, sine_zero]
    have h := congrArg Complex.ofReal h1
    push_cast at h ⊢
    linear_combination Complex.sin (Real.pi * z) * h
  · rw [iteratedDerivWithin_sine c 2 z hz, sine_two, sine_zero, sine_zero]
    have h := congrArg Complex.ofReal h2
    push_cast at h ⊢
    linear_combination Complex.sin (Real.pi * z) * h
  · rw [iteratedDerivWithin_sine w 2 0 (by simp), sine_two, e0, mul_zero]
  · rw [iteratedDerivWithin_sine w 2 1 (by simp), sine_two, e1, mul_zero]
  · have h3 : Real.sin (Real.pi * (1 / 2)) = 1 := by rw [mul_one_div, Real.sin_pi_div_two]
    simpa only [sine_zero, h3, mul_one, ne_eq, Complex.ofReal_eq_zero] using h0

/-- For all `a > 0`, `Pr > 0` and real `s ≥ 0` there is a mode with growth rate `s` for some
`Ra > 0`, and both plates are stress-free (`W'' = 0`). With `q = π ^ 2 + a ^ 2`, the proof uses
`W = sin (π * z)`, `Θ = sin (π * z) / (s + q)` and `Ra = q * (s + q) * (s / Pr + q) / a ^ 2`. -/
example {a Pr s : ℝ} (ha : 0 < a) (hPr : 0 < Pr) (hs : 0 ≤ s) :
    ∃ (Ra : ℝ) (W Θ : ℝ → ℂ), 0 < Ra ∧ RayleighBenardMode a Ra Pr s W Θ ∧
      iteratedDerivWithin 2 W (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 W (Icc 0 1) 1 = 0 := by
  have hq : 0 < s + (Real.pi ^ 2 + a ^ 2) := by positivity
  refine ⟨(Real.pi ^ 2 + a ^ 2) * (s + (Real.pi ^ 2 + a ^ 2)) * (s / Pr + (Real.pi ^ 2 + a ^ 2))
    / a ^ 2, sine 1 0, sine (1 / (s + (Real.pi ^ 2 + a ^ 2))) 0, by positivity,
    sine_mode ha hPr ?_ ?_ (Or.inl one_ne_zero), ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [iteratedDerivWithin_sine 1 2 0 (by simp), sine_two]
    simp [sine_zero]
  · rw [iteratedDerivWithin_sine 1 2 1 (by simp), sine_two]
    simp [sine_zero]

/-- A marginal mode: `W = (π ^ 2 + a ^ 2) * sin (π * z)` and `Θ = sin (π * z)` form a mode with
`σ = 0` at `Ra = (π ^ 2 + a ^ 2) ^ 3 / a ^ 2`. -/
example {a Pr : ℝ} (ha : 0 < a) (hPr : 0 < Pr) :
    RayleighBenardMode a ((Real.pi ^ 2 + a ^ 2) ^ 3 / a ^ 2) Pr 0
      (sine (Real.pi ^ 2 + a ^ 2) 0) (sine 1 0) := by
  refine Complex.ofReal_zero ▸ sine_mode ha hPr ?_ (by ring) (Or.inr one_ne_zero)
  field_simp
  ring

/-- The case of zero vertical velocity occurs: at `Ra = 0`, `W = 0` and `Θ = sin (π * z)` form a
mode with growth rate `-(π ^ 2 + a ^ 2)`. -/
example {a Pr : ℝ} (ha : 0 < a) (hPr : 0 < Pr) :
    RayleighBenardMode a 0 Pr ((-(Real.pi ^ 2 + a ^ 2) : ℝ) : ℂ) (fun _ => 0) (sine 1 0) := by
  have h0 : sine 0 0 = fun _ => 0 := funext fun z => by simp [sine_zero]
  exact h0 ▸ sine_mode ha hPr (by ring) (by ring) (Or.inr one_ne_zero)

#print axioms RayleighBenardMode.integral_conj_W_mul_Θ
#print axioms RayleighBenardMode.integral_momentum
#print axioms RayleighBenardMode.energy_identity
#print axioms RayleighBenardMode.exchange_of_stabilities
#print axioms RayleighBenardMode.eq_zero_of_re_eq_zero

end PhyslibExtTest.FluidDynamics.HydrodynamicStability.ExchangeOfStabilities
