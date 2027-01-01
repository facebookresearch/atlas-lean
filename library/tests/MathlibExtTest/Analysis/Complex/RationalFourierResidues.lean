/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RationalFourierResidues
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests of half-plane residues for Fourier integrals

The quadratic denominator tests the sign and normalization with one pole in each half-plane.
The linear denominator tests an empty residue sum and conditional convergence.
-/

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Real

namespace RationalFourierResiduesTest

private def HasValue (f : ℝ → ℂ) (v : ℂ) : Prop :=
  ∃ L U : ℂ, Tendsto (fun A : ℝ => ∫ x in -A..0, f x) atTop (𝓝 L) ∧
    Tendsto (fun B : ℝ => ∫ x in 0..B, f x) atTop (𝓝 U) ∧ (L + U) / (2 * π) = v

private theorem simple_residue {a : ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (closedBall a 1)) :
    residue (fun z => (z - a)⁻¹ • g z) a = g a := by
  rw [residue_eq_circleIntegral (Ω := closedBall a 1) (r := 1) _ one_pos Subset.rfl,
    hg.circleIntegral_sub_inv_smul (mem_ball_self one_pos), inv_smul_smul₀ two_pi_I_ne_zero]
  exact fun z hz => ((differentiableWithinAt_id.sub_const a).inv (sub_ne_zero.mpr hz.2)).smul
    ((hg z hz.1).mono sdiff_subset)

private noncomputable def quad (k : ℝ) (z : ℂ) := exp (-I * k * z) / (z ^ 2 + 1)

private theorem quad_residue (k : ℝ) {a : ℂ} (ha : a ^ 2 = -1) (habs : ‖a‖ = 1) :
    residue (quad k) a = exp (-I * k * a) / (a + a) := by
  let g (z : ℂ) := exp (-I * k * z) / (z + a)
  have hfun : quad k = fun z => (z - a)⁻¹ • g z := by
    funext z
    have hfac : z ^ 2 + 1 = (z - a) * (z + a) := by linear_combination ha
    simp [quad, g, hfac, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [hfun]
  apply simple_residue
  refine (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => exp (-I * k * z)) _).div
    (differentiable_id.add_const a).differentiableOn ?_
  intro z hz he
  have hez : z = -a := eq_neg_of_add_eq_zero_left he
  have hn : ‖z - a‖ = 2 := by
    rw [hez, show -a - a = -(2 * a) by ring, norm_neg, norm_mul, norm_ofNat, habs, mul_one]
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (hn ▸ (mem_closedBall_iff_norm.mp hz))

private theorem quadratic (k : ℝ) (hk : k ≠ 0) :
    HasValue (fun x => quad k (x : ℂ)) ((Real.exp (-|k|) : ℝ) / 2 : ℂ) := by
  let Q : ℂ[X] := X ^ 2 + 1
  have hd : (1 : ℂ[X]).degree < Q.degree := by
    rw [show Q = X ^ 2 + C (1 : ℂ) by simp [Q], degree_X_pow_add_C (by decide), degree_one]
    decide
  have hn (x : ℝ) : Q.eval (x : ℂ) ≠ 0 := by
    simpa [Q, ← ofReal_pow, ← ofReal_one, ← ofReal_add] using
      (ofReal_ne_zero.mpr (by positivity : x ^ 2 + 1 ≠ 0))
  have hfac : Q = (X - C I) * (X - C (-I)) := by
    rw [map_neg]
    have hi : C I ^ 2 = (-1 : ℂ[X]) := by rw [← map_pow, I_sq, map_neg, map_one]
    dsimp [Q]
    linear_combination hi
  have hroots : Q.roots.toFinset = {I, -I} := by
    rw [hfac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
    simp [Finset.pair_comm]
  have hfun : (fun z : ℂ => exp (-I * k * z) * ((1 : ℂ[X]).eval z / Q.eval z)) = quad k := by
    funext z
    simp [quad, Q, div_eq_mul_inv]
  obtain ⟨L, U, hL, hU, hlo, hup⟩ := rationalFourier_halfPlane_residues hd hn hk
  rw [hfun] at hL hU hlo hup
  refine ⟨L, U, hL, hU, ?_⟩
  rcases hk.lt_or_gt with h | h
  · have hp : ({I, -I} : Finset ℂ).filter (fun a => 0 < a.im) = {I} := by
      norm_num [Finset.filter_insert, Finset.filter_singleton]
    rw [hup h, hroots, hp, Finset.sum_singleton, abs_of_neg h, neg_neg, quad_residue k I_sq norm_I]
    rw [show -I * (k : ℂ) * I = k by linear_combination -(k : ℂ) * I_sq, ofReal_exp]
    field_simp
    ring
  · have hp : ({I, -I} : Finset ℂ).filter (fun a => a.im < 0) = {-I} := by
      norm_num [Finset.filter_insert, Finset.filter_singleton]
    rw [hlo h, hroots, hp, Finset.sum_singleton, abs_of_pos h,
      quad_residue k (a := -I) (by simp) (by simp), ofReal_exp, ofReal_neg]
    rw [show -I * (k : ℂ) * -I = -k by linear_combination (k : ℂ) * I_sq]
    field_simp
    ring

example : HasValue (fun x => quad 1 (x : ℂ)) ((Real.exp (-1) : ℝ) / 2 : ℂ) := by
  simpa using quadratic 1 (by norm_num)

example : HasValue (fun x => quad (-1) (x : ℂ)) ((Real.exp (-1) : ℝ) / 2 : ℂ) := by
  simpa using quadratic (-1) (by norm_num)

private noncomputable def linearPhase (k : ℝ) (z : ℂ) := exp (-I * k * z) / (z - I)

private theorem linear_ne (x : ℝ) : (x : ℂ) - I ≠ 0 :=
  sub_ne_zero.mpr fun h => by simpa using congrArg im h

private theorem linear_value (k : ℝ) (hk : k ≠ 0) : HasValue (fun x => linearPhase k (x : ℂ))
    (if 0 < k then 0 else I * (Real.exp k : ℝ)) := by
  let Q : ℂ[X] := X - C I
  have hd : (1 : ℂ[X]).degree < Q.degree := by simp [Q]
  have hn (x : ℝ) : Q.eval (x : ℂ) ≠ 0 := by simpa [Q] using linear_ne x
  have hfun : (fun z : ℂ => exp (-I * k * z) * ((1 : ℂ[X]).eval z / Q.eval z)) =
      linearPhase k := by funext z; simp [linearPhase, Q, div_eq_mul_inv]
  obtain ⟨L, U, hL, hU, hlo, hup⟩ := rationalFourier_halfPlane_residues hd hn hk
  rw [hfun] at hL hU hlo hup
  refine ⟨L, U, hL, hU, ?_⟩
  rcases hk.lt_or_gt with h | h
  · rw [ite_eq_right h.not_gt, hup h]
    simp only [Q, roots_X_sub_C, Multiset.toFinset_singleton, Finset.filter_singleton,
      I_im, zero_lt_one, ite_true, Finset.sum_singleton]
    have he : residue (linearPhase k) I = exp (-I * k * I) := by
      rw [show linearPhase k = fun z => (z - I)⁻¹ • exp (-I * k * z) by
        funext z; simp [linearPhase, div_eq_mul_inv, mul_comm]]
      apply simple_residue
      fun_prop
    rw [he, show -I * (k : ℂ) * I = k by linear_combination -(k : ℂ) * I_sq, ofReal_exp]
  · rw [ite_eq_left h, hlo h]
    norm_num [Q, Finset.filter_singleton]

example (k : ℝ) (hk : 0 < k) : HasValue (fun x => linearPhase k (x : ℂ)) 0 := by
  simpa [hk] using linear_value k hk.ne'

example (k : ℝ) (hk : k < 0) :
    HasValue (fun x => linearPhase k (x : ℂ)) (I * (Real.exp k : ℝ)) := by
  simpa [hk.not_gt] using linear_value k hk.ne

example : ¬Integrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - I)) := by
  intro hint
  apply not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl
  apply ((hint.norm.const_mul 2).integrableOn).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 1 < x := hx
  have hb : ‖(x : ℂ) - I‖ ≤ 2 * x := calc
    _ ≤ ‖(x : ℂ)‖ + ‖I‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_I, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hnorm := norm_pos_iff.mpr (linear_ne x)
  rw [Real.rpow_neg_one, norm_inv, Real.norm_eq_abs, abs_of_pos (by linarith), norm_div, norm_one,
    ← one_div x, mul_one_div, div_le_div_iff₀ (by linarith : 0 < x) hnorm]
  simpa using hb

-- The common factor vanishes at the test point; the reduced denominator does not.
example (k : ℝ) : residue (fun z => exp (-I * k * z) *
    ((X - C I : ℂ[X]).eval z / ((X - C I) * (X + C I)).eval z)) I = 0 := by
  have hn : (X + C I : ℂ[X]).eval I ≠ 0 := by
    rw [eval_add, eval_X, eval_C, ← two_mul]
    exact mul_ne_zero two_ne_zero I_ne_zero
  simpa only [mul_one] using rationalFourier_residue_of_canceled_factor (1 : ℂ[X])
    (D := X - C I) (Q := X + C I) (X_sub_C_ne_zero I) hn k

end RationalFourierResiduesTest
