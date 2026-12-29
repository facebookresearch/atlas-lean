/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DiophantineApproximation.SecondDerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Derivative bounds on a dyadic interval

Take natural numbers `M ≥ 1`, `B ≤ 2M` and real `0 < F ≤ M²`. For a twice continuously
differentiable real phase on the real line, assume `F/(1024M) ≤ -f' ≤ F/(2M)` and
`f'' ≥ F/(1024M²)` on `[M,2M]`. Use cancellation between consecutive integers on
`[M,B)` for `F ≤ M` and the curvature bound for `F > M`.
-/

namespace MetaMathlibExt

open Finset Real
open Complex (I)

local notation "E" => fun x : ℝ ↦ Complex.exp (2 * π * I * (x : ℂ))

private lemma sum_nat_phase_le {M B : ℕ} (hb : M < B) (f : ℝ → ℝ) :
    ‖∑ n ∈ Ico M B, E (f n)‖ ≤ ‖∑ n ∈ Icc (M : ℤ) B, E (f n)‖ + 1 := by
  have h : ∑ n ∈ Icc M B, E (f n) = ∑ n ∈ Icc (M : ℤ) B, E (f n) := by
    refine sum_bij' (fun i _ => (i : ℤ)) (fun i _ => i.toNat) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp only [mem_Icc]; intros; omega
    · simp
    · simp only [mem_Icc]; intros; omega
    · simp
  have he : ‖E (f B)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [← h, ← sum_Ico_add_eq_sum_Icc hb.le, ← he]
  simpa using norm_le_norm_add_norm_sub
    ((∑ n ∈ Ico M B, E (f n)) + E (f B)) (∑ n ∈ Ico M B, E (f n))

private lemma curvature_bound {M F : ℝ} (hM : 0 < M) (hf : M ≤ F) (hf' : F ≤ M ^ 2) :
    (F / M + 2) * (4 / √(F / (1024 * M ^ 2)) + 3) + 1 ≤ 400 * √F := by
  have hF := hM.trans_le hf
  have hs := Real.sqrt_pos.mpr hF
  have hsl : √F ≤ M := Real.sqrt_le_iff.mpr ⟨hM.le, hf'⟩
  have h₁ : 1 ≤ F / M := (one_le_div hM).mpr hf
  have h₂ : F / M ≤ √F := by
    rw [div_le_iff₀ hM]
    exact (Real.sq_sqrt hF.le).symm.le.trans (by rw [sq]; gcongr)
  have h₃ : 1 ≤ M / √F := (one_le_div hs).mpr hsl
  have he : √(F / (1024 * M ^ 2)) = √F / (32 * M) := by
    rw [Real.sqrt_div hF.le, show (1024 : ℝ) * M ^ 2 = (32 * M) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [he]
  calc
    _ ≤ 3 * (F / M) * (131 * (M / √F)) + 1 := by
      have ha : F / M + 2 ≤ 3 * (F / M) := by linarith
      have hb : 4 / (√F / (32 * M)) + 3 ≤ 131 * (M / √F) := by
        rw [show 4 / (√F / (32 * M)) = 128 * (M / √F) by field_simp; ring]
        linarith
      gcongr
    _ = 393 * √F + 1 := by
      congr 1
      field_simp
      rw [Real.sq_sqrt hF.le]
      ring
    _ ≤ _ := by linarith

/-- **Two ranges for a decreasing convex phase.** Take natural numbers $M≥1$, $B≤2M$, real
$0<F≤M^2$ and a twice continuously differentiable real phase $f$ on the real line. On
$[M,2M]$ suppose
$F/(1024M)≤-f'≤F/(2M)$ and $f''≥F/(1024M^2)$. Then the sum $S$ of $e^{2π i f(n)}$
on $[M,B)$ satisfies $F|S|≤2050M$ if $F≤M$, and $|S|≤400\sqrt F$ otherwise. -/
public theorem norm_sum_phase_two_ranges {M B : ℕ} (hM : 1 ≤ M) (hB : B ≤ 2 * M)
    {F : ℝ} (hF : 0 < F) (hFM : F ≤ (M : ℝ) ^ 2) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hd : ∀ x ∈ Set.Icc (M : ℝ) (2 * M), F / (1024 * M) ≤ -deriv f x ∧
      -deriv f x ≤ F / (2 * M) ∧ F / (1024 * M ^ 2) ≤ deriv (deriv f) x) :
    if F ≤ M then ‖∑ n ∈ Ico M B, E (f n)‖ * F ≤ 2050 * M
    else ‖∑ n ∈ Ico M B, E (f n)‖ ≤ 400 * √F := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  by_cases hb : M < B
  swap
  · rw [Ico_eq_empty_of_le (by omega : B ≤ M), sum_empty, norm_zero, zero_mul]
    split <;> positivity
  have hab : (M : ℤ) < B := by exact_mod_cast hb
  have H (x : ℝ) (hx : x ∈ Set.Icc ((M : ℤ) : ℝ) ((B : ℤ) : ℝ)) :=
    hd x (by
      push_cast at hx
      exact ⟨hx.1, hx.2.trans (by exact_mod_cast hB)⟩)
  have hl := H _ (Set.left_mem_Icc.mpr (Int.cast_le.mpr hab.le))
  have hr := H _ (Set.right_mem_Icc.mpr (Int.cast_le.mpr hab.le))
  have hδ : 0 < F / (1024 * M) := by positivity
  split
  next h =>
    have hf' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' hf
    have hmono : MonotoneOn (deriv f) (Set.Icc ((M : ℤ) : ℝ) ((B : ℤ) : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf'.continuous.continuousOn
        (hf'.differentiable (by decide)).differentiableOn fun x hx => ?_
      exact le_trans (by positivity) (H x (interior_subset hx)).2.2
    have h₁ : F / (2 * M) ≤ 1 / 2 := by field_simp; linarith
    have h₂ : F / (1024 * M) ≤ 1 / 2 := by field_simp; linarith
    have hs := norm_sum_away (k := -1) hab.le hδ (hf.differentiable (by decide)) hmono
      (by push_cast; push_cast at hl; linarith) (by push_cast; push_cast at hr; linarith)
    apply (mul_le_mul_of_nonneg_right ((sum_nat_phase_le hb f).trans
      (add_le_add_left hs 1)) hF.le).trans
    field_simp
    linarith
  next h =>
    have hs := norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two hab hf
      (by positivity : 0 < F / (1024 * M ^ 2)) (.inl fun x hx => (H x hx).2.2)
    have ha : |deriv f ((B : ℤ) : ℝ) - deriv f ((M : ℤ) : ℝ)| ≤ F / M := by
      have : F / (2 * M) = F / M / 2 := by ring
      rw [abs_le]
      constructor <;> linarith
    apply (sum_nat_phase_le hb f).trans
    apply (add_le_add_left hs 1).trans
    exact le_trans (by gcongr) (curvature_bound hm (le_of_not_ge h) hFM)

end MetaMathlibExt
