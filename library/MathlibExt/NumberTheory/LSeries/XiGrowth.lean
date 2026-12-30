/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.RiemannXi
public import Mathlib.Analysis.Calculus.LogDeriv
import MathlibExt.Analysis.Complex.EvenZeros
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sign of the real part of the logarithmic derivative of the Riemann xi function

A growth bound on large circles lets us compare the logarithmic derivative at a
pair of points related by the functional equation.
-/

open Complex Filter

namespace RiemannXi

variable {s : ℂ} {R : ℝ}

/-- Under the Riemann hypothesis every zero of the Riemann xi function has real part
one half. -/
public theorem re_eq_half_of_riemannXi_eq_zero (hRH : RiemannHypothesis) (h : riemannXi s = 0) :
    s.re = 1 / 2 := by
  obtain ⟨hpos, hlt⟩ := riemannXi_mem_strip h
  have hs : s ≠ 0 := by rintro rfl; simp at hpos
  have hs' : s ≠ 1 := by rintro rfl; simp at hlt
  apply hRH s _ _ hs'
  · rw [riemannXi_eq_mul_completedRiemannZeta hs hs'] at h
    have hzero := (mul_eq_zero.mp h).resolve_left
      (div_ne_zero (mul_ne_zero hs (sub_ne_zero.mpr hs')) two_ne_zero)
    rw [riemannZeta_def_of_ne_zero hs, hzero, zero_div]
  · rintro ⟨n, rfl⟩
    norm_num [mul_re] at hpos
    linarith [(Nat.cast_nonneg (α := ℝ) n)]

/-- Under the Riemann hypothesis the Riemann xi function has no zero strictly
to the right of the critical line. -/
public theorem riemannXi_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) (hs : 1 / 2 < s.re) :
    riemannXi s ≠ 0 :=
  fun h => hs.ne' (re_eq_half_of_riemannXi_eq_zero hRH h)

private theorem gamma_bound (hr : 20 ≤ R) (hs : 1 / 2 ≤ s.re)
    (hlo : 4 * R - 1 ≤ ‖s‖) (hhi : ‖s‖ ≤ 4 * R + 1) :
    ‖Gammaℝ s‖ ≤ (R ^ 2) ^ ⌈3 * R⌉₊ := by
  have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos, div_ofNat_re, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hn : 3 * R ≤ (⌈3 * R⌉₊ : ℝ) := Nat.le_ceil _
  have hu : (⌈3 * R⌉₊ : ℝ) ≤ R ^ 2 := by
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * R by linarith)]
  have h1 : 2 ≤ ‖s / 2‖ := by rw [norm_div, norm_ofNat]; linarith
  have h2 : 1 ≤ ‖s / 2 + 1‖ := by
    have h := norm_sub_norm_le (s / 2) (-1 : ℂ)
    rw [norm_neg, norm_one, sub_neg_eq_add] at h
    linarith
  have h3 : 2 ≤ (s / 2 + 1 + 1).re := by
    rw [add_re, add_re, div_ofNat_re, one_re]
    linarith
  rw [Gammaℝ_def, norm_mul]
  calc
    _ ≤ ‖Gamma (s / 2)‖ := mul_le_of_le_one_left (norm_nonneg _) hpi
    _ ≤ ‖Gamma (s / 2 + 1)‖ := norm_Gamma_le_norm_Gamma_add_one (by linarith)
    _ ≤ ‖Gamma (s / 2 + 1 + 1)‖ := norm_Gamma_le_norm_Gamma_add_one h2
    _ ≤ Real.Gamma (s / 2 + 1 + 1).re :=
      MetaMathlibExt.norm_Gamma_le_Gamma_re (by linarith)
    _ ≤ Real.Gamma (↑⌈3 * R⌉₊ + 1) := by
      apply Real.Gamma_strictMonoOn_Ici.monotoneOn h3
      · change 2 ≤ (⌈3 * R⌉₊ : ℝ) + 1
        linarith
      rw [add_re, add_re, div_ofNat_re, one_re]
      linarith [re_le_norm s]
    _ = (↑(⌈3 * R⌉₊.factorial) : ℝ) := Real.Gamma_nat_eq_factorial _
    _ ≤ (⌈3 * R⌉₊ : ℝ) ^ ⌈3 * R⌉₊ := by exact_mod_cast Nat.factorial_le_pow _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hu _

private theorem xi_bound (hr : 20 ≤ R) (hs : 1 / 2 ≤ s.re)
    (hlo : 4 * R - 1 ≤ ‖s‖) (hhi : ‖s‖ ≤ 4 * R + 1) :
    ‖2 * riemannXi s‖ ≤ Real.exp (10 * R * Real.log R) := by
  have hlow : 1 ≤ ‖s - 1‖ := by linarith [norm_sub_norm_le s 1, norm_one (α := ℂ)]
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs1 : s ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (by linarith : 0 < ‖s - 1‖))
  have hpos : 0 < s.re := by linarith
  have hz : ‖riemannZeta s‖ ≤ R ^ 2 := by
    apply (MetaMathlibExt.norm_riemannZeta_le_of_re_pos hpos hs1).trans
    have h1 : 1 / ‖s - 1‖ ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h2 : ‖s‖ / s.re ≤ 2 * ‖s‖ := (div_le_iff₀ hpos).mpr (by nlinarith [norm_nonneg s])
    nlinarith
  have hΓ := Gammaℝ_ne_zero_of_re_pos hpos
  have he : 2 * riemannXi s = s * (s - 1) * (riemannZeta s * Gammaℝ s) := by
    rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0,
      div_mul_cancel₀ _ hΓ]
    ring
  rw [he, norm_mul, norm_mul, norm_mul]
  have hs2 : ‖s‖ ≤ R ^ 2 := by nlinarith
  have hs3 : ‖s - 1‖ ≤ R ^ 2 := by nlinarith [norm_sub_le s 1, norm_one (α := ℂ)]
  calc
    _ ≤ R ^ 2 * R ^ 2 * (R ^ 2 * (R ^ 2) ^ ⌈3 * R⌉₊) := by
      have := gamma_bound hr hs hlo hhi
      gcongr
    _ = R ^ (2 * (⌈3 * R⌉₊ + 3)) := by rw [pow_mul, pow_add]; ring
    _ ≤ _ := by
      have hp : 0 < R := by linarith
      apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
      rw [Real.log_pow, Real.log_exp]
      push_cast
      exact mul_le_mul_of_nonneg_right
        (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * R by linarith)])
        (Real.log_nonneg (by linarith))

/-- On the circle of radius `4R` centered at one, for `R ≥ 20`, twice the modulus of
the Riemann xi function is at most `exp (10 R log R)`. -/
public theorem norm_two_mul_riemannXi_le (hr : 20 ≤ R) (hu : ‖s‖ = 4 * R) :
    ‖2 * riemannXi (1 + s)‖ ≤ Real.exp (10 * R * Real.log R) := by
  by_cases h : 1 / 2 ≤ (1 + s).re
  · apply xi_bound hr h
    · have h' := norm_sub_norm_le s (-1 : ℂ)
      rw [norm_neg, norm_one, sub_neg_eq_add, add_comm s] at h'
      linarith
    · linarith [norm_add_le (1 : ℂ) s, norm_one (α := ℂ)]
  · rw [← riemannXi_one_sub (1 + s), show 1 - (1 + s) = -s by ring]
    rw [add_re, one_re] at h
    exact xi_bound hr (by rw [neg_re]; linarith) (by rw [norm_neg]; linarith)
      (by rw [norm_neg]; linarith)

private theorem logDeriv_shift (z : ℂ) :
    logDeriv (fun u => 2 * riemannXi (1 + u)) z = logDeriv riemannXi (1 + z) := by
  rw [logDeriv_const_mul _ _ two_ne_zero]
  have hd := (hasDerivAt_id' z).const_add 1
  change logDeriv (riemannXi ∘ fun u => 1 + u) z = _
  rw [logDeriv_comp (differentiable_riemannXi _) hd.differentiableAt, hd.deriv, mul_one]

/-- Under the Riemann hypothesis the logarithmic derivative of the Riemann xi function
has nonnegative real part on the open half-plane `1/2 < re s`. -/
public theorem logDeriv_riemannXi_re_nonneg (hRH : RiemannHypothesis) (hs : 1 / 2 < s.re) :
    0 ≤ (logDeriv riemannXi s).re := by
  have hs' := riemannXi_ne_zero_of_half_lt_re hRH hs
  let f := fun z : ℂ => 2 * riemannXi (1 + z)
  have hf : Differentiable ℂ f :=
    (differentiable_riemannXi.comp (differentiable_id.const_add 1)).const_mul _
  have h0 : f 0 = 1 := by norm_num [f, riemannXi]
  have hw : f (-s) ≠ 0 := by
    simpa [f, ← sub_eq_add_neg, riemannXi_one_sub] using hs'
  have hz : f (s - 1) ≠ 0 := by simpa [f] using hs'
  have h := MetaMathlibExt.logDeriv_re_le_of_zeros_between hf h0 (C := 10) (by norm_num)
    ((eventually_ge_atTop 20).mono fun _ hr _ hu => norm_two_mul_riemannXi_le hr hu) hw hz
  have hl (a : ℂ) (ha : f a = 0) : (-s).re ≤ a.re ∧ a.re ≤ (s - 1).re := by
    have he := re_eq_half_of_riemannXi_eq_zero hRH
      ((mul_eq_zero.mp ha).resolve_left two_ne_zero)
    rw [add_re, one_re] at he
    rw [neg_re, sub_re, one_re]
    constructor <;> linarith
  specialize h hl
  have hsymm : logDeriv riemannXi s = -logDeriv riemannXi (1 - s) := by
    have hd := (hasDerivAt_id' s).const_sub 1
    have he : riemannXi ∘ (fun u => 1 - u) = riemannXi := funext riemannXi_one_sub
    have hc := logDeriv_comp (f := riemannXi) (g := fun u => 1 - u)
      (differentiable_riemannXi _) hd.differentiableAt
    rw [he, hd.deriv, mul_neg_one] at hc
    exact hc
  unfold f at h
  rw [logDeriv_shift, logDeriv_shift, ← sub_eq_add_neg, add_sub_cancel, ← neg_eq_iff_eq_neg.mpr
    hsymm, neg_re] at h
  linarith

end RiemannXi
