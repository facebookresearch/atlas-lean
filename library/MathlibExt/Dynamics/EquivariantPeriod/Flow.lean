/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EquivariantPeriod.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase and conserved amplitude of the equivariant center

A scalar integrating factor recovers a differentiable phase for each solution.
The factor controlling radial growth cancels the factor in the evolution of
the invariant-line coordinate. The resulting amplitude determines both the
radius and the angular speed as functions of the phase.
-/

open MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

namespace MathlibExt.Dynamics.EquivariantPeriod

variable {n k : ℕ} {x : ℝ → ℂ} {z : ℂ}

/-- For positive indices, a nonzero point on the side `U > 0` has positive amplitude. -/
public lemma A_pos (hn : 0 < n) (hk : 0 < k) (hz : z ≠ 0) (hU : 0 < U n k z) :
    0 < A n k z :=
  div_pos (pow_pos (norm_pos_iff.mpr hz) _)
    (mul_pos (a_pos hn hk) (Real.rpow_pos_of_pos hU _))

/-- The amplitude recovers the radial power at a point with `U > 0` for positive indices. -/
public lemma amplitude_eq (hn : 0 < n) (hk : 0 < k) (hU : 0 < U n k z) :
    ‖z‖ ^ m n k = a n k * A n k z * U n k z ^ (1 - a n k) := by
  have ha := (a_pos hn hk).ne'
  have hp := (Real.rpow_pos_of_pos hU (1 - a n k)).ne'
  unfold A
  field_simp

private lemma im_W {θ : ℝ} (n k : ℕ)
    (he : z = (‖z‖ : ℂ) * Complex.exp (θ * Complex.I)) :
    (W n k z).im = ‖z‖ ^ m n k * Real.sin (k * θ) := by
  have hz : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := Complex.mul_conj' z
  have hpow : z ^ k = (‖z‖ : ℂ) ^ k * Complex.exp (↑((k : ℝ) * θ) * Complex.I) := by
    calc
      z ^ k = ((‖z‖ : ℂ) * Complex.exp (θ * Complex.I)) ^ k := congrArg (· ^ k) he
      _ = _ := by
        rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  have hw : W n k z = (↑(‖z‖ ^ m n k) : ℂ) * Complex.exp (↑((k : ℝ) * θ) * Complex.I) := by
    rw [W, hz, hpow, Complex.ofReal_pow, m, pow_add, pow_mul, mul_assoc]
  rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- At a point with positive level coordinate and positive indices, its phase fixes
the normalized displacement from `U = 1` through the sine of the multiplied angle. -/
public lemma sin_eq (hn : 0 < n) (hk : 0 < k) (hU : 0 < U n k z) {θ : ℝ}
    (he : z = (‖z‖ : ℂ) * Complex.exp (θ * Complex.I)) :
    (U n k z - 1) / U n k z ^ (1 - a n k) = A n k z * Real.sin (k * θ) := by
  have ha := (a_pos hn hk).ne'
  have hp := (Real.rpow_pos_of_pos hU (1 - a n k)).ne'
  rw [show U n k z - 1 = (W n k z).im / a n k by simp [U], im_W n k he,
    amplitude_eq hn hk hU]
  field_simp

private lemma integral_deriv {p : ℝ → ℝ} (hp : Continuous p) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, p s) (p t) t :=
  intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 t)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt

-- Integrate the logarithmic multiplier, using the initial argument only once.
private lemma polar_growth (hx : IsSolution n k x) (h0 : x 0 = z) :
    ∃ θ : ℝ → ℝ, ∀ t : ℝ,
      HasDerivAt θ (1 + (W n k (x t)).im) t ∧
      x t = (↑(‖z‖ * Real.exp (∫ s in (0 : ℝ)..t, (W n k (x s)).re)) : ℂ) *
        Complex.exp (θ t * Complex.I) := by
  let X (s : ℝ) := (W n k (x s)).re
  let V (s : ℝ) := 1 + (W n k (x s)).im
  let M (t : ℝ) := ∫ s in (0 : ℝ)..t, X s
  let D (t : ℝ) := ∫ s in (0 : ℝ)..t, V s
  let F (t : ℝ) := (M t : ℂ) + Complex.I * (D t : ℂ)
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun s => (hx s).continuousAt
  have hX : Continuous X := by unfold X W; fun_prop
  have hV : Continuous V := by unfold V W; fun_prop
  have hF (t : ℝ) : HasDerivAt F (↑(X t) + Complex.I * ↑(V t)) t :=
    (integral_deriv hX t).ofReal_comp.add ((integral_deriv hV t).ofReal_comp.const_mul _)
  have hi (t : ℝ) : HasDerivAt (fun s => x s * Complex.exp (-F s)) 0 t := by
    apply ((solution_deriv hx t).mul (hF t).neg.cexp).congr_deriv
    unfold X V
    ring
  refine ⟨fun t => Complex.arg z + D t, fun t => ⟨(integral_deriv hV t).const_add _, ?_⟩⟩
  have he := is_const_of_deriv_eq_zero (f := fun s => x s * Complex.exp (-F s))
    (fun s => (hi s).differentiableAt) (fun s => (hi s).deriv) t 0
  have hzero : F 0 = 0 := by simp [F, M, D]
  rw [hzero, h0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg, ← div_eq_mul_inv,
    div_eq_iff (Complex.exp_ne_zero _)] at he
  change x t = ↑(‖z‖ * Real.exp (M t)) * Complex.exp (↑(Complex.arg z + D t) * Complex.I)
  rw [he]
  unfold F
  rw [Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_add,
    add_mul, Complex.exp_add]
  calc
    _ = ((‖z‖ : ℂ) * Complex.exp (↑(Complex.arg z) * Complex.I)) *
        (Complex.exp (M t) * Complex.exp (Complex.I * ↑(D t))) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by rw [mul_comm Complex.I (D t : ℂ)]; ring

private lemma scale_identity (n : ℕ) (hk : 0 < k) (r : ℝ) :
    (((m n k : ℝ) + k) * r) * (1 - a n k) = m n k * r := by
  have hpos := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) (m n k))
    (show (0 : ℝ) < k from Nat.cast_pos.mpr hk)
  unfold a
  field_simp
  ring

-- The exponential factors in the radial and level coordinates cancel.
private lemma norm_growth (hn : 0 < n) (hk : 0 < k) (hx : IsSolution n k x) (h0 : x 0 = z)
    (hU : 0 < U n k z) (t : ℝ)
    (he : ‖x t‖ = ‖z‖ * Real.exp (∫ s in (0 : ℝ)..t, (W n k (x s)).re)) :
    ‖x t‖ ^ m n k = a n k * A n k z * U n k (x t) ^ (1 - a n k) := by
  rw [he, mul_pow, amplitude_eq hn hk hU, ← Real.exp_nat_mul, U_along_solution hn hk hx t,
    h0, Real.mul_rpow hU.le (Real.exp_pos _).le, ← Real.exp_mul, scale_identity n hk,
    mul_assoc (a n k * A n k z)]

/-- For positive indices, a solution starting at a nonzero point on the side `U > 0`
admits a differentiable real phase at all times. The initial amplitude recovers the
radial power and the normalized displacement of the level coordinate along this solution. -/
public lemma exists_phase (hn : 0 < n) (hk : 0 < k) (hx : IsSolution n k x) (h0 : x 0 = z)
    (hz : z ≠ 0) (hU : 0 < U n k z) :
    ∃ θ : ℝ → ℝ, ∀ t : ℝ,
      HasDerivAt θ (1 + a n k * (U n k (x t) - 1)) t ∧
      x t = (‖x t‖ : ℂ) * Complex.exp (θ t * Complex.I) ∧
      0 < U n k (x t) ∧
      ‖x t‖ ^ m n k = a n k * A n k z * U n k (x t) ^ (1 - a n k) ∧
      (U n k (x t) - 1) / U n k (x t) ^ (1 - a n k) = A n k z * Real.sin (k * θ t) := by
  obtain ⟨θ, hθ⟩ := polar_growth hx h0
  refine ⟨θ, fun t => ?_⟩
  obtain ⟨hd, he⟩ := hθ t
  have ha := a_pos hn hk
  have ht : 0 < U n k (x t) := by
    rw [U_along_solution hn hk hx t, h0]
    exact mul_pos hU (Real.exp_pos _)
  have hr : ‖x t‖ = ‖z‖ * Real.exp (∫ s in (0 : ℝ)..t, (W n k (x s)).re) := by
    have h := congrArg norm he
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (norm_pos_iff.mpr hz) (Real.exp_pos _))] at h
    exact h
  have hp : x t = (‖x t‖ : ℂ) * Complex.exp (θ t * Complex.I) := by rw [hr, ← he]
  have hpow := norm_growth hn hk hx h0 hU t hr
  refine ⟨hd.congr_deriv ?_, hp, ht, hpow, ?_⟩
  · rw [U, add_sub_cancel_left, mul_div_cancel₀ _ ha.ne']
  · have hA : A n k (x t) = A n k z := by
      rw [amplitude_eq hn hk ht] at hpow
      exact mul_left_cancel₀ ha.ne'
        (mul_right_cancel₀ (Real.rpow_pos_of_pos ht _).ne' hpow)
    rw [sin_eq hn hk ht hp, hA]

end MathlibExt.Dynamics.EquivariantPeriod
