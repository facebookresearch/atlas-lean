/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.SeamCoordinates
public import MathlibExt.Analysis.AMR22Problem2070.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # The matching complex power and its trace discrepancy -/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BankLaine

open _root_.Complex Filter Topology Metric Set ConformalWelding MeasureTheory
open scoped ContDiff ComplexConjugate

/-- The power whose monodromy identifies `x` above and `3x` below on the negative axis. -/
def β : ℂ := 2 * Real.pi * I / (2 * Real.pi * I - Real.log 3)

/-- The reciprocal of the real part of the welding power. -/
def ρ : ℝ := 1 + (Real.log 3 / (2 * Real.pi)) ^ 2

/-- Powers shifted into the two open half-planes, with the principal branch in each. -/
def model : Pair := (fun z => (z + I) ^ β, fun z => (z - I) ^ β)

/-- The growth order lies strictly between one and two. -/
theorem orderBounds : 1 < ρ ∧ ρ < 2 := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h : Real.log 3 / (2 * Real.pi) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_three, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h₀ : 0 < Real.log 3 / (2 * Real.pi) := by positivity
  unfold ρ
  constructor <;> nlinarith

/-- The real part of the power is the inverse order. -/
theorem beta_re : β.re = ρ⁻¹ := by
  have hπ := Real.pi_pos
  unfold β ρ
  generalize Real.log 3 = t
  norm_num [div_re, normSq_apply]
  have hn : 0 < t ^ 2 + 4 * Real.pi ^ 2 := by positivity
  field_simp
  ring

/-- The real part of the leading power is strictly between `1/2` and `1`. -/
theorem beta_bounds : 1 / 2 < β.re ∧ β.re < 1 := by
  rw [beta_re, ← one_div]
  obtain ⟨hl, hu⟩ := orderBounds
  constructor
  · exact one_div_lt_one_div_of_lt (by linarith) hu
  · exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

/-- Uniform upper constant for the argument factor of the complex power. -/
def argumentFactor := Real.exp (Real.pi * |β.im|)

/-- For `z ≠ 0` the principal power's norm lies between `‖z‖ ^ β.re` divided by
`argumentFactor` and `‖z‖ ^ β.re` multiplied by that same constant. -/
theorem power_bounds {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ ^ β.re / argumentFactor ≤ ‖z ^ β‖ ∧ ‖z ^ β‖ ≤ argumentFactor * ‖z‖ ^ β.re := by
  have h := abs_le.mp (show |z.arg * β.im| ≤ Real.pi * |β.im| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _))
  rw [norm_cpow_of_ne_zero hz]
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (Real.exp_le_exp.mpr h.2)
  · rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
    unfold argumentFactor
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [h.1])) (by positivity)

private def X (x : ℝ) : ℂ := x + I
private def Y (x : ℝ) : ℂ := seam x - I
private def slope (x : ℝ) : ℝ := if x < 0 then 3 else 1
private def ratio (x : ℝ) := Y x / ((slope x : ℂ) * X x)
private def gap (x : ℝ) := Y x ^ β - X x ^ β

private lemma X_slit (x : ℝ) : X x ∈ slitPlane := by simp [X, mem_slitPlane_iff]
private lemma Y_slit (x : ℝ) : Y x ∈ slitPlane := by simp [Y, mem_slitPlane_iff]
private lemma X_ne (x : ℝ) : X x ≠ 0 := slitPlane_ne_zero (X_slit x)
private lemma Y_ne (x : ℝ) : Y x ≠ 0 := slitPlane_ne_zero (Y_slit x)

/-- The logarithmic period that preserves the power across the negative seam. -/
theorem period : (2 * Real.pi * I - Real.log 3) * β = 2 * Real.pi * I := by
  have hn : 2 * Real.pi * I - (Real.log 3 : ℂ) ≠ 0 := by
    intro h
    have := congrArg im h
    rw [sub_im, ofReal_im] at this
    norm_num at this
  exact mul_div_cancel₀ _ hn

private lemma log_ratio {x : ℝ} (h : 0 < (ratio x).re) (hy : x < 0 → seam x < 0) :
    Y x ^ β = X x ^ β * ratio x ^ β := by
  have hp : 0 < slope x := by unfold slope; split <;> norm_num
  have hne := X_ne x
  have hne' := Y_ne x
  have hr : ratio x ≠ 0 := by intro hz; simp [hz] at h
  have hs : (slope x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have he : exp (log (Y x)) = exp (log (X x) + log (ratio x) + (Real.log (slope x) : ℂ)) := by
    rw [exp_log hne', exp_add, exp_add, exp_log hne, exp_log hr, ← ofReal_exp, Real.exp_log hp]
    unfold ratio
    field_simp
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg im hk
  simp only [log_im, add_im, ofReal_im, add_zero, mul_im, intCast_re, intCast_im, zero_mul,
    add_zero, mul_re, ofReal_re, I_re, I_im] at hi
  norm_num at hi
  have hu : 0 ≤ (X x).arg := arg_nonneg_iff.mpr (by simp [X])
  have hl : (Y x).arg < 0 := arg_neg_iff.mpr (by simp [Y])
  have hv := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  have hk₀ : k ≤ 0 := by
    by_contra! hn
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero hne', cpow_def_of_ne_zero hne, cpow_def_of_ne_zero hr, ← exp_add]
  by_cases hx : x < 0
  · have ha : Real.pi / 2 < (X x).arg := lt_of_not_ge fun hh => by
      rcases arg_le_pi_div_two_iff.mp hh with h₁ | h₁
      · exact (not_le.mpr hx) (by simpa [X] using h₁)
      · norm_num [X] at h₁
    have hb : (Y x).arg < -(Real.pi / 2) := by
      have hd := not_le.mp (mt abs_arg_le_pi_div_two_iff.mp
        (by simpa [Y] using not_le.mpr (hy hx) : ¬ 0 ≤ (Y x).re))
      rw [abs_of_neg hl] at hd
      linarith
    have hk₁ : k ≠ 0 := by intro he'; rw [he'] at hi; norm_num at hi; linarith [Real.pi_pos]
    have hk₂ : -1 ≤ k := by
      by_contra! hn
      have h2 : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      nlinarith [neg_pi_lt_arg (Y x), arg_le_pi (X x), Real.pi_pos]
    rw [show k = -1 by omega, show slope x = 3 from ite_eq_left hx] at hk
    have hlog : log (Y x) * β = log (X x) * β + log (ratio x) * β - 2 * Real.pi * I := by
      rw [hk]
      push_cast
      linear_combination -period
    rw [hlog, exp_sub, exp_two_pi_mul_I, div_one]
  · have ha : (X x).arg ≤ Real.pi / 2 :=
      arg_le_pi_div_two_iff.mpr (Or.inl (by simpa [X] using le_of_not_gt hx))
    have hk₁ : 0 ≤ k := by
      by_contra! hn
      have h2 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [neg_pi_lt_arg (Y x), Real.pi_pos]
    rw [show k = 0 by omega, show slope x = 1 from ite_eq_right hx] at hk
    simp only [Real.log_one, ofReal_zero, add_zero, Int.cast_zero, zero_mul] at hk
    rw [hk, add_mul]

private lemma shifted {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun u : ℂ => u ^ β) (β * z ^ β / z) z := by
  have h := (hasDerivAt_id' z).cpow_const (c := β) hz
  rw [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one, mul_one, ← mul_div_assoc] at h
  exact h

private lemma X_deriv (x : ℝ) : HasDerivAt (fun x => X x ^ β) (β * X x ^ β / X x) x := by
  have h : HasDerivAt (fun z : ℂ => (z + I) ^ β) (β * X x ^ β / X x) x := by
    simpa only [mul_one, Function.comp_def] using
      (shifted (X_slit x)).comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).add_const I)
  exact h.comp_ofReal

private lemma Y_deriv (x : ℝ) : HasDerivAt (fun x => Y x ^ β)
    (β * Y x ^ β / Y x * deriv seam x) x := by
  have h : HasDerivAt (fun z : ℂ => (z - I) ^ β) (β * Y x ^ β / Y x) (seam x : ℂ) := by
    simpa only [mul_one, Function.comp_def] using
      (shifted (Y_slit x)).comp (seam x : ℂ) ((hasDerivAt_id' (seam x : ℂ)).sub_const I)
  have hd := h.comp_ofReal.scomp x (seam_bounds.1 x).hasDerivAt
  rw [real_smul, mul_comm] at hd
  exact hd

private lemma gap_smooth : ContDiff ℝ 1 gap := by
  have hx : ContDiff ℝ 1 X := ofRealCLM.contDiff.add contDiff_const
  have hy : ContDiff ℝ 1 Y := (ofRealCLM.contDiff.comp seam_smooth).sub contDiff_const
  have hp (z : ℂ) (hz : z ∈ slitPlane) : ContDiffAt ℝ 1 (fun u : ℂ => u ^ β) z :=
    ((analyticAt_id.cpow analyticAt_const hz).restrictScalars).contDiffAt
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((hp _ (Y_slit x)).comp x hy.contDiffAt).sub ((hp _ (X_slit x)).comp x hx.contDiffAt)

private lemma gap_identity (x : ℝ) :
    deriv gap x * (Y x * X x) = β * (gap x * (↑(deriv seam x) : ℂ) * X x +
      X x ^ β * ((↑(deriv seam x) : ℂ) * X x - Y x)) := by
  have h : HasDerivAt gap _ x := (Y_deriv x).sub (X_deriv x)
  rw [h.deriv]
  unfold gap
  have ha := X_ne x
  have hb := Y_ne x
  field_simp
  ring

private lemma trace_errors : ∃ C : ℝ, 1 ≤ C ∧ ∀ x,
    ‖Y x - slope x * X x‖ ≤ C ∧ ‖(↑(deriv seam x) : ℂ) * X x - Y x‖ ≤ C := by
  obtain ⟨-, -, hl, hu, K, hK⟩ := seam_bounds
  refine ⟨|K| + 10, by linarith [abs_nonneg K], fun x => ?_⟩
  have ht : |seam x - slope x * x| + |x| * |deriv seam x - slope x| ≤ K := hK x
  have h₀ : |slope x| ≤ 3 := by unfold slope; split <;> norm_num
  constructor
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp [X, Y]
    have h₁ := abs_le.mp h₀
    have h₂ := mul_nonneg (abs_nonneg x) (abs_nonneg (deriv seam x - slope x))
    cases abs_cases (-1 - slope x) <;> linarith [le_abs_self K]
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [X, Y, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_im,
      mul_im, add_zero, add_re, I_re, add_im, I_im, mul_one, zero_add, zero_sub, sub_neg_eq_add]
    have ht' : |deriv seam x * x - seam x| ≤ K := by
      rw [show deriv seam x * x - seam x = x * (deriv seam x - slope x) -
        (seam x - slope x * x) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, add_comm]
      exact ht
    rw [abs_of_nonneg (by linarith [hl x] : 0 ≤ deriv seam x + 1)]
    linarith [le_abs_self K, hu x]

private lemma X_bound (x : ℝ) : 1 ≤ ‖X x‖ := by
  simpa [X] using abs_im_le_norm (X x)

private lemma Y_bound (x : ℝ) : 1 ≤ ‖Y x‖ := by
  simpa [Y] using abs_im_le_norm (Y x)

private lemma X_re (x : ℝ) : |x| ≤ ‖X x‖ := by simpa [X] using abs_re_le_norm (X x)

private lemma gap_bound : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, ‖gap x‖ * ‖X x‖ ≤ B * ‖X x‖ ^ β.re := by
  obtain ⟨C, hC, hc⟩ := trace_errors
  have hC₀ : 0 < C := by linarith
  obtain ⟨K, hK, he⟩ := ((shifted one_mem_slitPlane).differentiableAt.isBigO_sub).exists_pos
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ z : ℂ in 𝓝 1,
    ‖z ^ β - 1‖ ≤ K * ‖z - 1‖ from by simpa only [one_cpow] using he.bound)
  let T := C / δ + 2 * C + 1
  have ht : 0 < T := by unfold T; positivity
  have ht₁ : 2 * C < T := by unfold T; linarith [div_pos hC₀ hδ]
  have ht₂ : C / δ < T := by unfold T; linarith
  have hX : Continuous X := (ofRealCLM.continuous.add continuous_const)
  obtain ⟨M, hM⟩ := (show IsCompact (Icc (-T) T) from isCompact_Icc).exists_bound_of_continuousOn
    (gap_smooth.continuous.norm.mul hX.norm).continuousOn
  have hap : 0 < argumentFactor := Real.exp_pos _
  let B := |M| + argumentFactor * K * C
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, fun x => ?_⟩
  have hr := X_bound x
  have hr' : 0 < ‖X x‖ := by linarith
  have ha : 0 < β.re := by linarith [beta_bounds.1]
  by_cases h : |x| ≤ T
  · have hv := hM x (abs_le.mp h)
    change ‖‖gap x‖ * ‖X x‖‖ ≤ M at hv
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hv
    refine hv.trans ((le_abs_self _).trans (le_trans ?_ (le_mul_of_one_le_right hB.le
      (Real.one_le_rpow hr ha.le))))
    exact le_add_of_nonneg_right (by positivity)
  have hs : 1 ≤ slope x := by unfold slope; split <;> norm_num
  have hs₀ : 0 < slope x := by linarith
  have he' : ‖ratio x - 1‖ * ‖X x‖ ≤ C := by
    have hn : (slope x : ℂ) * X x ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hs₀.ne') (X_ne x)
    rw [ratio, div_sub_one hn, norm_div, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hs₀, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [← mul_assoc C (slope x)]
    exact mul_le_mul_of_nonneg_right ((hc x).1.trans (le_mul_of_one_le_right hC₀.le hs)) hr'.le
  have h₁ : C / δ < ‖X x‖ := ht₂.trans ((lt_of_not_ge h).trans_le (X_re x))
  have h₂ : 2 * C < ‖X x‖ := ht₁.trans ((lt_of_not_ge h).trans_le (X_re x))
  have hratio : ‖ratio x - 1‖ < δ := by
    apply lt_of_mul_lt_mul_right _ hr'.le
    exact he'.trans_lt (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp h₁)
  have hpos : 0 < (ratio x).re := by
    have h₃ : ‖ratio x - 1‖ < 1 := by nlinarith
    have := (abs_re_le_norm _).trans_lt h₃
    rw [sub_re, one_re] at this
    linarith [(abs_lt.mp this).1]
  have hy (hx : x < 0) : seam x < 0 := by
    have h₃ := (abs_re_le_norm _).trans (hc x).1
    simp [X, Y, slope, hx] at h₃
    rw [abs_of_neg hx] at h
    linarith [(abs_le.mp h₃).2]
  have hgap : gap x = X x ^ β * (ratio x ^ β - 1) := by
    rw [gap, log_ratio hpos hy, mul_sub, mul_one]
  have hnear : ‖ratio x ^ β - 1‖ ≤ K * ‖ratio x - 1‖ :=
    hd (mem_ball.mpr (by rwa [dist_eq_norm]))
  rw [hgap, norm_mul]
  calc
    _ ≤ argumentFactor * ‖X x‖ ^ β.re * (K * ‖ratio x - 1‖) * ‖X x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul (power_bounds (X_ne x)).2 hnear
        (norm_nonneg _) (by positivity)) hr'.le
    _ = (argumentFactor * K * (‖ratio x - 1‖ * ‖X x‖)) * ‖X x‖ ^ β.re := by ring
    _ ≤ B * ‖X x‖ ^ β.re := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ argumentFactor * K)).trans
        (le_add_of_nonneg_left (abs_nonneg _))) (by positivity)

private lemma gap_deriv_bound : ∃ B : ℝ, 0 < B ∧ ∀ x,
    ‖deriv gap x‖ * ‖X x‖ ^ 2 ≤ B * ‖X x‖ ^ β.re := by
  obtain ⟨C, hC, hc⟩ := trace_errors
  obtain ⟨K, hK, hk⟩ := gap_bound
  have hc₀ : 0 < C := by linarith
  have ha : 0 < argumentFactor := Real.exp_pos _
  let B := (1 + C) * ‖β‖ * (8 * K + argumentFactor * C)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B + 1, by positivity, fun x => ?_⟩
  have hcomp : ‖X x‖ ≤ (1 + C) * ‖Y x‖ := by
    have h := norm_le_norm_sub_add ((slope x : ℂ) * X x) (Y x)
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_sub_rev] at h
    have hs : 1 ≤ |slope x| := by unfold slope; split <;> norm_num
    nlinarith [Y_bound x, norm_nonneg (X x), (hc x).1]
  have h₁ : ‖(↑(deriv seam x) : ℂ)‖ ≤ 8 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [seam_bounds.2.2.1 x])]
    exact seam_bounds.2.2.2.1 x
  have h₂ : ‖deriv gap x‖ * (‖Y x‖ * ‖X x‖) ≤
      ‖β‖ * ((8 * K + argumentFactor * C) * ‖X x‖ ^ β.re) := by
    rw [← norm_mul, ← norm_mul, gap_identity, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, add_mul]
    apply add_le_add
    · rw [mul_comm ‖gap x‖, mul_assoc, mul_assoc]
      exact mul_le_mul h₁ (hk x) (by positivity) (by norm_num)
    · rw [mul_right_comm argumentFactor]
      exact mul_le_mul (power_bounds (X_ne x)).2 (hc x).2 (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖deriv gap x‖ * (((1 + C) * ‖Y x‖) * ‖X x‖) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcomp (norm_nonneg _))
        (norm_nonneg _)
    _ = (1 + C) * (‖deriv gap x‖ * (‖Y x‖ * ‖X x‖)) := by ring
    _ ≤ (1 + C) * (‖β‖ * ((8 * K + argumentFactor * C) * ‖X x‖ ^ β.re)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = B * ‖X x‖ ^ β.re := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private def weight (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2
private def numerator (x : ℝ) := gap x * (1 + (x : ℂ) ^ 2)
private def correction (z : ℂ) := (↑((weight z)⁻¹) : ℂ) * numerator z.re

private lemma weight_pos (z : ℂ) : 0 < weight z := by unfold weight; positivity

private lemma weight_real (x : ℝ) : ‖X x‖ ^ 2 = weight x := by
  unfold weight
  rw [← normSq_eq_norm_sq, normSq_apply, norm_real, Real.norm_eq_abs, sq_abs]
  simp [X]
  ring

private lemma weight_eq (z : ℂ) : (weight z : ℂ) = 1 + z * conj z := by
  rw [mul_conj, normSq_eq_norm_sq, weight, ofReal_add, ofReal_one]

private lemma weight_le (z : ℂ) : ‖X z.re‖ ^ 2 ≤ weight z := by
  rw [weight_real, weight, weight, norm_real, Real.norm_eq_abs, sq_abs]
  exact add_le_add le_rfl (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm z) 2)

private lemma correction_smooth : ContDiff ℝ 1 correction := by
  have hw : ContDiff ℝ 1 weight := contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hn : ContDiff ℝ 1 numerator := gap_smooth.mul (contDiff_const.add (ofRealCLM.contDiff.pow 2))
  exact (ofRealCLM.contDiff.comp (hw.inv fun z => (weight_pos z).ne')).mul
    (hn.comp reCLM.contDiff)

private lemma correction_eq (z : ℂ) : (weight z : ℂ) * correction z = numerator z.re := by
  rw [correction, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr (weight_pos z).ne'),
    one_mul]

private lemma correction_real (x : ℝ) : correction x = gap x := by
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr (weight_pos x).ne')
  rw [correction_eq, numerator, ofReal_re, weight, norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

private lemma correction_bound {K : ℝ} (hK : 0 < K)
    (hk : ∀ x : ℝ, ‖gap x‖ * ‖X x‖ ≤ K * ‖X x‖ ^ β.re) (z : ℂ) :
    ‖correction z‖ ≤ K ∧ ‖correction z‖ * ‖z‖ ≤ K * weight z ^ (β.re / 2) := by
  have he : weight z * ‖correction z‖ = ‖gap z.re‖ * ‖X z.re‖ ^ 2 := by
    have h := congrArg norm (correction_eq z)
    have hv : 1 + (z.re : ℂ) ^ 2 = ↑(weight z.re) := by
      rw [weight, norm_real, Real.norm_eq_abs, sq_abs]; push_cast; rfl
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos z), numerator,
      norm_mul, hv, norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos _), ← weight_real] at h
    exact h
  have h₁ : ‖gap z.re‖ ≤ K := by
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one (X_bound z.re))
    apply (hk z.re).trans
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (X_bound _)
      beta_bounds.2.le).trans_eq (Real.rpow_one _)) hK.le
  refine ⟨le_of_mul_le_mul_left ?_ (weight_pos z), le_of_mul_le_mul_left ?_ (weight_pos z)⟩
  · rw [he, mul_comm (weight z)]
    exact mul_le_mul h₁ (weight_le z) (sq_nonneg _) hK.le
  have h₂ : ‖X z.re‖ ^ β.re ≤ weight z ^ (β.re / 2) := by
    have ht := Real.rpow_le_rpow (sq_nonneg _) (weight_le z)
      (by linarith [beta_bounds.1] : 0 ≤ β.re / 2)
    rwa [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _
      (two_ne_zero : (2 : ℝ) ≠ 0)] at ht
  have h₃ : ‖X z.re‖ * ‖z‖ ≤ weight z := by
    have hz : ‖z‖ ^ 2 ≤ weight z := by unfold weight; linarith
    nlinarith [weight_le z, sq_nonneg (‖X z.re‖ - ‖z‖)]
  rw [← mul_assoc, he, sq, ← mul_assoc, mul_assoc (‖gap z.re‖ * _), mul_comm (weight z)]
  exact mul_le_mul ((hk _).trans (mul_le_mul_of_nonneg_left h₂ hK.le)) h₃
    (by positivity) (mul_nonneg hK.le (Real.rpow_nonneg (weight_pos _).le _))

private lemma correction_deriv (z : ℂ) :
    (weight z : ℂ) * partialD I correction z =
      (deriv gap z.re * (1 + (z.re : ℂ) ^ 2) + gap z.re * (2 * z.re)) / 2 - correction z * z := by
  let w (t : ℂ) := 1 + t * conj t
  have hw : DifferentiableAt ℝ w z :=
    (differentiableAt_id.mul (conjCLE.differentiableAt)).const_add _
  have hb : barDerivAlong w 1 z = z := by
    have hc : barDerivAlong conjCLE 1 z = 1 := by
      rw [barDerivAlong, show fderiv ℝ conjCLE z = _ from
        (conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).fderiv]
      simp
      ring
    have h := barDerivAlong_fun_mul (differentiableAt_id (𝕜 := ℝ) (x := z))
      (conjCLE.differentiableAt) 1
    rw [hc, barDerivAlong_eq_zero_of_differentiableAt differentiableAt_id] at h
    have ha := barDerivAlong_fun_add (differentiableAt_const (1 : ℂ))
      (differentiableAt_id.mul (conjCLE.differentiableAt (x := z))) 1
    change barDerivAlong w 1 z = barDerivAlong (fun _ => 1) 1 z +
      barDerivAlong (fun y => id y * conjCLE y) 1 z at ha
    rw [ha, barDerivAlong_const, h]
    simp
  have hd := (gap_smooth.differentiable one_ne_zero z.re).hasDerivAt
  have hnum : HasDerivAt numerator (deriv gap z.re * (1 + (z.re : ℂ) ^ 2) +
      gap z.re * (2 * z.re)) z.re := by
    refine (hd.mul ((((hasDerivAt_id' z.re).ofReal_comp).pow 2).const_add 1)).congr_deriv ?_
    simp
  have he := barDerivAlong_fun_mul hw (correction_smooth.differentiable one_ne_zero z) 1
  have heq : (fun t => w t * correction t) = numerator ∘ reCLM := by
    funext t
    rw [show w t = weight t from (weight_eq t).symm, correction_eq]
    rfl
  rw [heq, hb, show w z = weight z from (weight_eq z).symm] at he
  have hh := hnum.hasFDerivAt.comp z reCLM.hasFDerivAt
  rw [barDerivAlong, barDerivAlong_one correction] at he
  change _ = (weight z : ℂ) * partialD I correction z + correction z * z at he
  rw [eq_sub_iff_add_eq, ← he]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (numerator ∘ re) z 1 +
    I * fderiv ℝ (numerator ∘ re) z (I • (1 : ℂ))) = _
  rw [hh.fderiv]
  simp
  ring

private lemma correction_finite : MemLp (partialD I correction) 2 volume := by
  obtain ⟨K, hK, hk⟩ := gap_bound
  obtain ⟨B, hB, hb⟩ := gap_deriv_bound
  let C := B + 2 * K
  have hC : 0 < C := by unfold C; positivity
  have hd := correction_smooth.continuous_fderiv one_ne_zero
  have hct : Continuous (partialD I correction) := continuous_const.mul
    ((hd.clm_apply continuous_const).add (continuous_const.mul (hd.clm_apply continuous_const)))
  rw [memLp_two_iff_integrable_sq_norm hct.aestronglyMeasurable]
  have hi : Integrable (fun z : ℂ => weight z ^ (-(4 - 2 * β.re) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by
      rw [finrank_real_complex, Nat.cast_ofNat]; linarith [beta_bounds.2])
  refine (hi.const_mul (C ^ 2)).mono' (hct.norm.pow 2).aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  have hp := weight_pos z
  have ht := Real.rpow_le_rpow (sq_nonneg _) (weight_le z)
    (by linarith [beta_bounds.1] : 0 ≤ β.re / 2)
  rw [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _
    (two_ne_zero : (2 : ℝ) ≠ 0)] at ht
  have h₁ : ‖deriv gap z.re * (1 + (z.re : ℂ) ^ 2)‖ ≤ B * weight z ^ (β.re / 2) := by
    have hv : 1 + (z.re : ℂ) ^ 2 = ↑(weight z.re) := by
      rw [weight, norm_real, Real.norm_eq_abs, sq_abs]; push_cast; rfl
    rw [norm_mul, hv, norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos _), ← weight_real]
    exact (hb _).trans (mul_le_mul_of_nonneg_left ht hB.le)
  have h₂ : ‖gap z.re * (2 * z.re)‖ ≤ 2 * (K * weight z ^ (β.re / 2)) := by
    rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (X_re z.re) (norm_nonneg _)).trans
      ((hk _).trans (mul_le_mul_of_nonneg_left ht hK.le))) (by norm_num)
  have h₃ := (correction_bound hK hk z).2
  have he : ‖partialD I correction z‖ ≤ C * weight z ^ (β.re / 2 - 1) := by
    rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ hp, mul_comm,
      ← Real.norm_of_nonneg hp.le, ← norm_real, ← norm_mul, correction_deriv]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_ofNat, norm_mul, norm_real, Real.norm_of_nonneg hp.le]
    have h₄ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    unfold C
    nlinarith [Real.rpow_pos_of_pos hp (β.re / 2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat]
  congr 2
  ring

private def safePower (z : ℂ) :=
  (Real.smoothTransition (4 * z.im ^ 2 - 1) : ℂ) * z ^ β

private lemma safe_smooth : ContDiff ℝ 1 safePower := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have ht : ContDiff ℝ 1 (fun w : ℂ => 4 * w.im ^ 2 - 1) :=
    (contDiff_const.mul (imCLM.contDiff.pow 2)).sub contDiff_const
  by_cases hz : z.im = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [ht.continuous.continuousAt.eventually
      (eventually_lt_nhds (by rw [hz]; norm_num : 4 * z.im ^ 2 - 1 < 0))] with w hw
    simp only [safePower, Real.smoothTransition.zero_of_nonpos (le_of_lt hw), ofReal_zero, zero_mul]
  have hp : ContDiffAt ℝ 1 (fun w : ℂ => w ^ β) z :=
    ((analyticAt_id.cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inr hz))).restrictScalars)
      |>.contDiffAt
  have hb := (Real.smoothTransition.contDiff (n := 1)).comp ht
  exact (ofRealCLM.contDiff.comp hb).contDiffAt.mul hp

private lemma safe_eq {z : ℂ} (hz : 1 ≤ |z.im|) :
    safePower =ᶠ[𝓝 z] fun w => w ^ β := by
  have ht : Continuous (fun w : ℂ => 4 * w.im ^ 2 - 1) := by fun_prop
  have hl : 1 < 4 * z.im ^ 2 - 1 := by nlinarith [sq_abs z.im]
  filter_upwards [(ht.tendsto z).eventually (eventually_gt_nhds hl)] with w hw
  simp only [safePower, Real.smoothTransition.one_of_one_le (le_of_lt hw), ofReal_one, one_mul]

private lemma power_close {s : Set ℂ} (hc : Convex ℝ s) (h : ∀ z ∈ s, 1 ≤ |z.im|)
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖y ^ β - x ^ β‖ ≤ ‖β‖ * argumentFactor * ‖y - x‖ := by
  have hs (z : ℂ) (hz : z ∈ s) : z ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr (abs_pos.mp (zero_lt_one.trans_le (h _ hz))))
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (shifted (hs z hz)).differentiableAt) _ hc hx hy
  intro z hz
  have hn := (h z hz).trans (abs_im_le_norm _)
  rw [(shifted (hs z hz)).deriv, norm_div, norm_mul, div_le_iff₀ (by linarith), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((power_bounds (slitPlane_ne_zero (hs z hz))).2.trans ?_)
    (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hn
    beta_bounds.2.le).trans_eq (Real.rpow_one _)) (Real.exp_pos _).le

private lemma model_close_upper {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    ‖model.1 w - model.1 z‖ ≤ ‖β‖ * argumentFactor * ‖w - z‖ := by
  have h := power_close (convex_halfSpace_im_ge 1)
    (fun u hu => le_trans hu (le_abs_self _)) (x := z + I) (y := w + I)
    (by simp [hz]) (by simp [hw])
  rwa [add_sub_add_right_eq_sub] at h

private lemma model_close_lower {z w : ℂ} (hz : z.im ≤ 0) (hw : w.im ≤ 0) :
    ‖model.2 w - model.2 z‖ ≤ ‖β‖ * argumentFactor * ‖w - z‖ := by
  have h := power_close (convex_halfSpace_im_le (-1))
    (fun u hu => by change u.im ≤ -1 at hu; linarith [neg_le_abs u.im]) (x := z - I) (y := w - I)
    (by simp [hz]) (by simp [hw])
  rwa [sub_sub_sub_cancel_right] at h

private def adjusted : Pair :=
  ((fun z => safePower (z + I)) + correction, fun z => safePower (z - I))

private lemma adjusted_above {z : ℂ} (h : 0 ≤ z.im) :
    adjusted.1 =ᶠ[𝓝 z] model.1 + correction := by
  have h₁ : 1 ≤ |(z + I).im| := le_trans (by simp [h]) (le_abs_self _)
  have ht : Continuous (fun w : ℂ => w + I) := by fun_prop
  filter_upwards [(ht.tendsto z).eventually (safe_eq h₁)] with w hw
  exact congrArg (· + correction w) hw

private lemma adjusted_below {z : ℂ} (h : z.im ≤ 0) :
    adjusted.2 =ᶠ[𝓝 z] model.2 := by
  have h₁ : 1 ≤ |(z - I).im| := le_trans (by simp; linarith) (neg_le_abs _)
  have ht : Continuous (fun w : ℂ => w - I) := by fun_prop
  exact (ht.tendsto z).eventually (safe_eq h₁)

private lemma adjusted_match : Matched seam adjusted := by
  refine ⟨(safe_smooth.comp (contDiff_id.add contDiff_const)).add correction_smooth,
    safe_smooth.comp (contDiff_id.sub contDiff_const), ?_⟩
  intro x
  rw [(adjusted_above (z := x) (by simp)).self_of_nhds,
    (adjusted_below (z := seam x) (by simp)).self_of_nhds, Pi.add_apply, correction_real]
  change X x ^ β + (Y x ^ β - X x ^ β) = Y x ^ β
  ring

private lemma adjusted_energy : MemLp (D I adjusted) 2 volume := by
  let U := {z : ℂ | 0 < z.im}
  have hu : MeasurableSet U := measurableSet_lt measurable_const continuous_im.measurable
  have he : D I adjusted = U.indicator (partialD I correction) := by
    funext z
    by_cases hz : 0 < z.im
    · rw [indicator_of_mem (show z ∈ U from hz), D, ConformalWelding.join, ite_eq_left hz]
      have h : DifferentiableAt ℂ model.1 z :=
        (differentiableAt_id.add_const I).cpow_const
          (mem_slitPlane_iff.mpr (Or.inr (by simp; linarith)))
      have hzero : partialD I model.1 z = 0 :=
        MathlibExt.Analysis.Complex.HartogsWanted.barDeriv_eq_zero_of_differentiableAt h
      change partialD I adjusted.1 z = _
      unfold partialD at *
      rw [(adjusted_above hz.le).fderiv_eq, fderiv_add (h.restrictScalars ℝ)
        (correction_smooth.differentiable one_ne_zero z)]
      simp only [add_apply]
      linear_combination hzero
    · rw [indicator_of_notMem (show z ∉ U from hz), D, ConformalWelding.join, ite_eq_right hz]
      have h : DifferentiableAt ℂ model.2 z :=
        (differentiableAt_id.sub_const I).cpow_const
          (mem_slitPlane_iff.mpr (Or.inr (by simp; linarith)))
      change partialD I adjusted.2 z = 0
      unfold partialD
      rw [(adjusted_below (le_of_not_gt hz)).fderiv_eq]
      exact MathlibExt.Analysis.Complex.HartogsWanted.barDeriv_eq_zero_of_differentiableAt h
  rw [he]
  exact correction_finite.indicator hu.nullMeasurableSet

private lemma seam_dist (x y : ℝ) : |seam x - seam y| ≤ 8 * |x - y| := by
  obtain ⟨hd, -, hl, hu, -⟩ := seam_bounds
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) (C := 8) (by
      intro z _
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hl z])]
      exact hu z) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- Existence of a real `C¹` matched pair with square-integrable `∂̄`, bounded local oscillation
on the physical plane, and bounded distance to the two shifted powers. -/
theorem modelEnergy :
    ∃ m, Matched seam m ∧ MemLp (D I m) 2 volume ∧ ∃ B : ℝ, 0 ≤ B ∧
      (∀ p q : ℝ × ℝ, |p.1 - q.1| ≤ 2 → |p.2 - q.2| ≤ 2 →
        ‖physical seam m p - physical seam m q‖ ≤ B) ∧
      ∀ p : ℝ × ℝ, ‖physical seam m p - physical seam model p‖ ≤ B := by
  obtain ⟨K, hK, hk⟩ := gap_bound
  let A := ‖β‖ * argumentFactor
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have ca (z : ℂ) (hz : 0 ≤ z.im) : ‖adjusted.1 z - model.1 z‖ ≤ K := by
    rw [(adjusted_above hz).self_of_nhds, Pi.add_apply, add_sub_cancel_left]
    exact (correction_bound hK hk z).1
  have above (p q : ℝ × ℝ) (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hx : |p.1 - q.1| ≤ 2)
      (hy : |p.2 - q.2| ≤ 2) :
      ‖adjusted.1 (point id p) - adjusted.1 (point id q)‖ ≤ K + 4 * A + K := by
    let z := point id p
    let w := point id q
    have h : ‖z - w‖ ≤ 4 := (norm_le_abs_re_add_abs_im _).trans (by
      change |p.1 - q.1| + |p.2 - q.2| ≤ 4; linarith)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (model.1 w) _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (model.1 z) _).trans (add_le_add (ca z hp) ?_)
      rw [mul_comm 4]
      exact (model_close_upper (z := w) (w := z) hq hp).trans (mul_le_mul_of_nonneg_left h hA)
    · rw [norm_sub_rev]; exact ca w hq
  have below (p q : ℝ × ℝ) (hp : p.2 ≤ 0) (hq : q.2 ≤ 0) (hx : |p.1 - q.1| ≤ 2)
      (hy : |p.2 - q.2| ≤ 2) :
      ‖adjusted.2 (point seam p) - adjusted.2 (point seam q)‖ ≤ 18 * A := by
    have h : ‖point seam p - point seam q‖ ≤ 18 := (norm_le_abs_re_add_abs_im _).trans (by
      change |seam p.1 - seam q.1| + |p.2 - q.2| ≤ 18
      linarith [seam_dist p.1 q.1])
    rw [(adjusted_below (z := point seam p) hp).self_of_nhds,
      (adjusted_below (z := point seam q) hq).self_of_nhds, mul_comm 18]
    exact (model_close_lower (z := point seam q) (w := point seam p) hq hp).trans
      (mul_le_mul_of_nonneg_left h hA)
  have cross (p q : ℝ × ℝ) (hp : 0 ≤ p.2) (hq : q.2 ≤ 0) (hx : |p.1 - q.1| ≤ 2)
      (hy : |p.2 - q.2| ≤ 2) :
      ‖adjusted.1 (point id p) - adjusted.2 (point seam q)‖ ≤ K + 4 * A + K + 18 * A := by
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    refine (norm_sub_le_norm_sub_add_norm_sub _ (adjusted.1 p.1) _).trans (add_le_add ?_ ?_)
    · exact above p (p.1, 0) hp le_rfl (by simp) (by
        change |p.2 - 0| ≤ 2; rw [sub_zero, abs_of_nonneg hp]; linarith)
    · rw [adjusted_match.2.2 p.1]
      exact below (p.1, 0) q le_rfl hq hx (by
        change |0 - q.2| ≤ 2; rw [zero_sub, abs_neg, abs_of_nonpos hq]; linarith)
  refine ⟨adjusted, adjusted_match, adjusted_energy, K + 4 * A + K + 18 * A,
    by positivity, ?_, ?_⟩
  · intro p q hx hy
    unfold physical
    split_ifs with hp hq hq
    · exact (above p q hp.le hq.le hx hy).trans (by linarith)
    · exact cross p q hp.le (le_of_not_gt hq) hx hy
    · rw [norm_sub_rev]
      exact cross q p hq.le (le_of_not_gt hp) ((abs_sub_comm _ _).trans_le hx)
        ((abs_sub_comm _ _).trans_le hy)
    · exact (below p q (le_of_not_gt hp) (le_of_not_gt hq) hx hy).trans (by linarith)
  · intro p
    unfold physical
    split
    next h => exact (ca (point id p) h.le).trans (by linarith)
    next h =>
      rw [(adjusted_below (z := point seam p) (le_of_not_gt h)).self_of_nhds, sub_self, norm_zero]
      positivity

end MathlibExt.Analysis.BankLaine
