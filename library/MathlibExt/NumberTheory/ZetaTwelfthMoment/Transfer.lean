/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Truncation
public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of the polynomial moment to the critical line

The alternating-series multiplier on the critical line has modulus at least `1/4`.
This permits an interval-by-interval transfer with an absolute constant.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Complex Filter
open scoped Real ComplexConjugate

private lemma multiplier (t : ℝ) :
    1 / 4 ≤ ‖(2 : ℂ) ^ (1 - (1 / 2 + t * I)) - 1‖ := by
  refine le_trans ?_ (norm_sub_norm_le _ _)
  have h : (1 - (1 / 2 + t * I) : ℂ).re = 1 / 2 := by norm_num
  have hm : ‖(2 : ℂ) ^ (1 - (1 / 2 + t * I))‖ = (2 : ℝ) ^ (1 - (1 / 2 + t * I) : ℂ).re := by
    simpa only [ofReal_ofNat] using Complex.norm_cpow_eq_rpow_re_of_pos
      (by norm_num : (0 : ℝ) < 2) (1 - (1 / 2 + t * I))
  rw [norm_one, hm, h, ← Real.sqrt_eq_rpow]
  have hs := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)).mpr
    (by norm_num : (5 / 4 : ℝ) ^ 2 < 2)
  linarith

/-- The twelfth power of the norm of the Riemann zeta function on the critical line is
continuous in the real height. -/
public lemma continuous_critical :
    Continuous (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + t * I)‖ ^ 12) := by
  apply Continuous.pow
  apply Continuous.norm
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hn : (1 / 2 : ℂ) + t * I ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
  exact (differentiableAt_riemannZeta hn).continuousAt.comp
    (f := fun u : ℝ ↦ (1 / 2 : ℂ) + u * I) (by fun_prop)

private lemma pointwise : ∃ K : ℝ, 0 < K ∧ ∀ T t : ℝ, 1 ≤ T → T ≤ t → t ≤ 2 * T →
    ‖riemannZeta (1 / 2 + t * I)‖ ^ 12 ≤
      (4 ^ 12 * 2 ^ 11 : ℝ) * (K ^ 12 + ‖polynomial T t‖ ^ 12) := by
  obtain ⟨K, hK, h⟩ := smooth_truncation
  refine ⟨K, hK, ?_⟩
  intro T t hT ha hb
  let s : ℂ := 1 / 2 + t * I
  let z := (2 : ℂ) ^ (1 - s) - 1
  have h₁ : ‖z * riemannZeta s - conj (polynomial T t)‖ ≤ K * T ^ (-(1 / 2 : ℝ)) := by
    simpa only [polynomialAt_half, ofReal_div, ofReal_one, ofReal_ofNat] using
      h (1 / 2) T t (by norm_num) hT (by linarith) (by linarith)
  have h₂ := h₁.trans (mul_le_of_le_one_right hK.le
    (Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)))
  have h₃ := (norm_le_norm_sub_add (z * riemannZeta s) (conj (polynomial T t))).trans
    (add_le_add_left h₂ _)
  rw [norm_mul, norm_conj] at h₃
  have h₄ : ‖riemannZeta s‖ ≤ 4 * (K + ‖polynomial T t‖) := by
    have hm : 1 / 4 ≤ ‖z‖ := multiplier t
    linarith [mul_le_mul_of_nonneg_right hm (norm_nonneg (riemannZeta s))]
  refine (pow_le_pow_left₀ (norm_nonneg _) h₄ 12).trans ?_
  rw [mul_pow, mul_assoc (4 ^ 12 : ℝ)]
  exact mul_le_mul_of_nonneg_left (add_pow_le hK.le (norm_nonneg _) 12) (by positivity)

/-- **Dyadic twelfth moment on the critical line.** There are a positive real constant `C`
and a real threshold `T₀` such that the integral of `|ζ(1/2 + it)|¹²` from `T` to `2T` is
at most `C T² (log T)¹⁶` for all real `T ≥ T₀`. -/
public theorem critical_dyadic :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T : ℝ, T₀ ≤ T →
      (∫ t in T..2 * T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 12) ≤ C * T ^ 2 * Real.log T ^ 16 := by
  obtain ⟨K, hk, hpt⟩ := pointwise
  obtain ⟨C, U, hpoly⟩ := polynomial_twelfth_moment_le_log
  obtain ⟨V, hv⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))
  let D : ℝ := 4 ^ 12 * 2 ^ 11
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D * (K ^ 12 + |C|), max U (max 1 V), by positivity, ?_⟩
  intro T hT
  obtain ⟨hu, h₁, hv'⟩ := (show U ≤ T ∧ 1 ≤ T ∧ V ≤ T by simpa [max_le_iff] using hT)
  have hl : 1 ≤ Real.log T := hv T hv'
  have ht := zero_lt_one.trans_le h₁
  have hp : Continuous (fun t ↦ ‖polynomial T t‖ ^ 12) := (continuous_polynomial T).norm.pow 12
  have hh : (∫ t in T..2 * T, ‖polynomial T t‖ ^ 12) ≤ |C| * T ^ 2 * Real.log T ^ 16 := by
    refine (intervalIntegral.integral_mono_interval (by linarith : T / 2 ≤ T)
      (by linarith : T ≤ 2 * T) (by linarith : 2 * T ≤ 3 * T)
      (Eventually.of_forall fun _ ↦ by positivity) (hp.intervalIntegrable _ _)).trans ?_
    exact (hpoly T hu).trans (by gcongr; exact le_abs_self C)
  have hi : Continuous (fun t ↦ D * (K ^ 12 + ‖polynomial T t‖ ^ 12)) :=
    continuous_const.mul (continuous_const.add hp)
  refine (intervalIntegral.integral_mono_on (by linarith : T ≤ 2 * T)
    (continuous_critical.intervalIntegrable _ _) (hi.intervalIntegrable _ _)
    (fun t h ↦ hpt T t h₁ h.1 h.2)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    (hp.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    show 2 * T - T = T by ring]
  have h₀ : T * K ^ 12 ≤ K ^ 12 * T ^ 2 * Real.log T ^ 16 := by
    rw [mul_comm T]
    exact le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide : 2 ≠ 0))
      (by positivity : 0 ≤ K ^ 12)) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  exact (mul_le_mul_of_nonneg_left (add_le_add h₀ hh) hd.le).trans_eq (by ring)

end MetaMathlibExt.ZetaTwelfthMoment
