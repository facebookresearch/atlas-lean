/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DirichletCharacter.PartialSumFourier
import MathlibExt.NumberTheory.LSeries.AbelContinuation

/-!
# Bounds for Dirichlet L-functions by level

For a nonprincipal Dirichlet character `χ` of positive level `q`,
`‖L(s, χ)‖ ≤ ‖s‖ * q / Re(s)` for `Re(s) > 0`, and `‖L(1, χ)‖ ≤ q^δ / δ` for `0 < δ ≤ 1`.
If `χ` is quadratic, then its L-function is real on the positive real axis.
-/

namespace MathlibExt.NumberTheory.QuadraticLValues

open Complex Filter Finset Asymptotics Set MeasureTheory
open scoped Topology

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem sum_eq (hne : χ ≠ 1) (n : ℕ) :
    abelPartialSum (fun k : ℕ => χ k) n = χ.partialSum n := by
  induction n with
  | zero => simp [abelPartialSum]
  | succ n ih =>
    have h := χ.partialSum_sub hne ((n : ZMod q) + 1)
    simp only [add_sub_cancel_right] at h
    unfold abelPartialSum at ih ⊢
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    linear_combination -h

private theorem sum_bound (hne : χ ≠ 1) (n : ℕ) :
    ‖abelPartialSum (fun k : ℕ => χ k) n‖ ≤ (q : ℝ) := by
  rw [sum_eq hne, DirichletCharacter.partialSum]
  calc
    _ ≤ ∑ k ∈ range (n : ZMod q).val, ‖χ (k + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n : ZMod q).val, (1 : ℝ) := sum_le_sum fun _ _ => χ.norm_le_one _
    _ ≤ (q : ℝ) := by
      simpa using (show ((n : ZMod q).val : ℝ) ≤ q by exact_mod_cast (n : ZMod q).val_lt.le)

private theorem eq_abel (hne : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = abelContinuation (fun k : ℕ => χ k) s := by
  have hO : (fun n => abelPartialSum (fun k : ℕ => χ k) n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    apply IsBigO.of_bound (q : ℝ)
    exact .of_forall fun n => by simpa using sum_bound hne n
  let U := {z : ℂ | 0 < z.re}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  have h₁ : AnalyticOnNhd ℂ χ.LFunction U := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hne).analyticAt z
  have h₂d : DifferentiableOn ℂ (abelContinuation (fun k : ℕ => χ k)) U :=
    fun z hz => (differentiableAt_abelContinuation _ hz hO).differentiableWithinAt
  have h₂ := h₂d.analyticOnNhd hu
  have hb : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := (2 : ℂ)) (by change 0 < (2 : ℂ).re; norm_num) _ hs
  filter_upwards [hb] with z hz
  rw [DirichletCharacter.LFunction_eq_LSeries _ hz]
  exact (abelContinuation_eq_LSeries _ (le_refl 0) (lt_trans zero_lt_one hz)
    (χ.LSeriesSummable_of_one_lt_re hz) hO).symm

private theorem bound_of_summatory (hne : χ ≠ 1) {s : ℂ} {a B : ℝ} (hs : 0 < s.re)
    (ha : a < s.re) (hbound : ∀ x : ℝ, 1 < x →
      ‖abelSummatory (fun k : ℕ => χ k) x‖ ≤ B * x ^ a) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * (B / (s.re - a)) := by
  have hpow : a - s.re - 1 < -1 := by linarith
  rw [eq_abel hne hs, abelContinuation, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∫ x : ℝ in Ioi 1, B * x ^ (a - s.re - 1) := by
      apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hpow zero_lt_one).const_mul B)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      have hx' : 0 < x := lt_trans zero_lt_one hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx']
      calc
        _ ≤ (B * x ^ a) * x ^ (-(s + 1)).re :=
          mul_le_mul_of_nonneg_right (hbound x hx) (Real.rpow_nonneg hx'.le _)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hx']; congr 2; simp; ring
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hpow zero_lt_one, Real.one_rpow]
      have he : a - s.re - 1 + 1 = -(s.re - a) := by ring
      rw [he, neg_div_neg_eq]
      ring

/-- For a nonprincipal Dirichlet character of positive level `q` and `s.re > 0`, the modulus
of its continued L-function is at most `‖s‖ * (q / s.re)`. -/
public theorem norm_LFunction_le_of_re_pos (hne : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * (q / s.re) := by
  simpa using bound_of_summatory hne (a := 0) (B := q) hs hs
    (fun x _ => by simpa [abelSummatory] using sum_bound hne ⌊x⌋₊)

omit [NeZero q] in
private theorem sum_bound_length (n : ℕ) :
    ‖abelPartialSum (fun k : ℕ => χ k) n‖ ≤ (n : ℝ) := by
  unfold abelPartialSum
  calc
    _ ≤ ∑ k ∈ Icc 1 n, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) := sum_le_sum fun _ _ => χ.norm_le_one _
    _ = (n : ℝ) := by simp

/-- For a nonprincipal character of positive level `q` and `0 < δ ≤ 1`, the L-value at one
has norm at most `q ^ δ / δ`. -/
public theorem norm_LFunction_one_le_rpow_div (hne : χ ≠ 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ‖χ.LFunction 1‖ ≤ (q : ℝ) ^ δ / δ := by
  have hb (x : ℝ) (hx : 1 < x) : ‖abelSummatory (fun k : ℕ => χ k) x‖ ≤
      (q : ℝ) ^ δ * x ^ (1 - δ) := by
    let A := ‖abelSummatory (fun k : ℕ => χ k) x‖
    have h₀ : 0 ≤ A := norm_nonneg _
    have h₁ : A ≤ (q : ℝ) := sum_bound hne _
    have h₂ : A ≤ x := (sum_bound_length (χ := χ) ⌊x⌋₊).trans (Nat.floor_le (by linarith))
    rcases h₀.eq_or_lt with he | hpos
    · change A ≤ _; rw [← he]; positivity
    calc
      A = A ^ δ * A ^ (1 - δ) := by rw [← Real.rpow_add hpos]; simp
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h₀ h₁ hδ.le)
        (Real.rpow_le_rpow h₀ h₂ (sub_nonneg.mpr hδ')) (Real.rpow_nonneg h₀ _) (by positivity)
  simpa using bound_of_summatory hne (s := 1) (a := 1 - δ) (B := (q : ℝ) ^ δ)
    (by norm_num) (by simpa using hδ) hb

/-- A nonprincipal quadratic character has real L-values on the positive real axis. -/
public theorem LFunction_im_eq_zero_of_quadratic (hne : χ ≠ 1) (hχ : χ ^ 2 = 1)
    {x : ℝ} (hx : 0 < x) :
    (χ.LFunction (x : ℂ)).im = 0 := by
  let f : ℕ → ℂ := fun k => χ k
  have hO : (fun n => abelPartialSum f n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) :=
    IsBigO.of_bound q (.of_forall fun n => by simpa [f] using sum_bound hne n)
  have hlim := tendsto_abelContinuation_Icc f (s := (x : ℂ)) hx hO
  have hterm (n : ℕ) : (LSeries.term f (x : ℂ) n).im = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_def]
    have hc : (n : ℂ) ^ (x : ℂ) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow (Nat.cast_nonneg n) x).symm
    rw [LSeries.term_of_ne_zero hn, hc, Complex.div_ofReal_im]
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ n with h | h | h <;> simp [f, h]
  rw [eq_abel hne hx]
  refine tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp hlim) ?_
  simpa only [Function.comp_def, Complex.im_sum, hterm, Finset.sum_const_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end MathlibExt.NumberTheory.QuadraticLValues
