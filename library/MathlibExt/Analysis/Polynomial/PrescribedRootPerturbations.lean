/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.Convex.TriangleEquality
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Perturbing polynomial coefficients to prescribe a root

The sensitivity of the value at $z$ to independent complex coefficient errors is the
weighted sum of the norms of the powers of $z$. A given error budget fills the whole disk
of that radius, not just its boundary. At the least budget and a nonzero site, the extremal
corrections are unique: all the terms in the correction must point along the residual.
-/

public section

open Finset

namespace Polynomial

variable {n : ℕ}

/-- **Polynomial with prescribed low-order coefficient increments.**
Add the increments $e_i$ to the coefficients of degrees $0\le i<n$, leaving all higher
coefficients unchanged.

Source: defined here. -/
@[expose] noncomputable def perturbLow (p : ℂ[X]) (e : Fin n → ℂ) : ℂ[X] :=
  p + ∑ i, monomial i.val (e i)

private lemma root_iff (p : ℂ[X]) (z : ℂ) (e : Fin n → ℂ) :
    (p.perturbLow e).IsRoot z ↔ ∑ i, e i * z ^ i.val = -p.eval z := by
  simp only [IsRoot, perturbLow, eval_add, eval_finsetSum, eval_monomial]
  constructor <;> intro h <;> linear_combination h

private lemma disk_fill {a : Fin n → ℂ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (t : ℂ) :
    (∃ e : Fin n → ℂ, (∀ i, ‖e i‖ ≤ w i) ∧ ∑ i, e i * a i = t) ↔
      ‖t‖ ≤ ∑ i, w i * ‖a i‖ := by
  let R := ∑ i, w i * ‖a i‖
  have hR : 0 ≤ R := sum_nonneg fun i _ ↦ mul_nonneg (hw i) (norm_nonneg _)
  constructor
  · rintro ⟨e, he, rfl⟩
    exact (norm_sum_le ..).trans (sum_le_sum (fun i _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (he i) (norm_nonneg _)))
  · intro ht
    rcases hR.eq_or_lt with hz | hp
    · have he : t = 0 := norm_le_zero_iff.mp (ht.trans_eq hz.symm)
      exact ⟨0, by simpa using hw, by simp [he]⟩
    let v := t / (R : ℂ)
    have hv : ‖v‖ ≤ 1 := by
      rw [show ‖v‖ = ‖t‖ / R by simp [v, Complex.norm_real, abs_of_pos hp]]
      exact (div_le_one hp).mpr ht
    let e (i : Fin n) := ((w i * ‖a i‖) • v) / a i
    refine ⟨e, fun i ↦ ?_, ?_⟩
    · by_cases hz : a i = 0
      · simpa [e, hz] using hw i
      · dsimp only [e]
        rw [norm_div, norm_smul, Real.norm_of_nonneg (mul_nonneg (hw i) (norm_nonneg _))]
        apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
        exact mul_le_of_le_one_right (mul_nonneg (hw i) (norm_nonneg _)) hv
    · have hprod (i : Fin n) : e i * a i = (w i * ‖a i‖) • v := by
        by_cases hz : a i = 0 <;> simp [e, hz]
      simp_rw [hprod]; rw [← sum_smul]; change R • (t / (R : ℂ)) = t
      rw [Complex.real_smul]; field_simp [show (R : ℂ) ≠ 0 by exact_mod_cast hp.ne']

/-- **Disk test for making a prescribed point a polynomial root.**
For $p\in\mathbb C[X]$, $r\ge0$ and nonnegative weights $w_i$ for $0\le i<n$, let
$A(z)=\sum_i w_i |z|^i$. Some changes $|e_i|\le r w_i$ to those coefficients make $z$ a
root exactly when $|p(z)|\le r A(z)$. This includes $z=0$ and $A(z)=0$.

Source: proved here. -/
theorem exists_perturbLow_root_iff (p : ℂ[X]) (z : ℂ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : 0 ≤ r) :
    (∃ e : Fin n → ℂ, (∀ i, ‖e i‖ ≤ r * w i) ∧ (p.perturbLow e).IsRoot z) ↔
      ‖p.eval z‖ ≤ r * ∑ i, w i * ‖z‖ ^ i.val := by
  simp only [root_iff]
  simpa only [norm_neg, norm_pow, mul_assoc, mul_sum] using
    disk_fill (a := fun i : Fin n ↦ z ^ i.val) (fun i ↦ mul_nonneg hr (hw i)) (-p.eval z)

/-- **Least weighted coefficient budget for prescribing a complex root.**
If $A=\sum_{i<n}w_i|z|^i>0$ and the weights are nonnegative, the least scale $r\ge0$ at
which the disks $|e_i|\le r w_i$ allow $z$ to be a root is $|p(z)|/A$.

Source: proved here. -/
theorem isLeast_perturbLow_root_scale (p : ℂ[X]) (z : ℂ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hA : 0 < ∑ i, w i * ‖z‖ ^ i.val) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ e : Fin n → ℂ, (∀ i, ‖e i‖ ≤ r * w i) ∧
      (p.perturbLow e).IsRoot z} (‖p.eval z‖ / ∑ i, w i * ‖z‖ ^ i.val) := by
  have hr := div_nonneg (norm_nonneg (p.eval z)) hA.le
  refine ⟨⟨hr, (exists_perturbLow_root_iff p z hw hr).mpr ?_⟩, fun r hr' ↦ ?_⟩
  · rw [div_mul_cancel₀ _ hA.ne']
  · exact (div_le_iff₀ hA).mpr ((exists_perturbLow_root_iff p z hw hr'.1).mp hr'.2)

/-- **Unique optimal coefficient changes for a nonzero prescribed root.**
Let $z\ne0$, $w_i\ge0$, $A=\sum_{i<n}w_i|z|^i>0$, and $r=|p(z)|/A$. There is exactly one
tuple of changes with $|e_i|\le r w_i$ making $z$ a root. Its evaluation terms are
$e_i z^i=(w_i |z|^i/A)(-p(z))$, including for zero weights or an already vanishing residual.

Source: proved here. -/
theorem optimal_perturbLow_root_iff (p : ℂ[X]) {z : ℂ} (hz : z ≠ 0) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hA : 0 < ∑ i, w i * ‖z‖ ^ i.val) (e : Fin n → ℂ) :
    let A := ∑ i, w i * ‖z‖ ^ i.val
    ((∀ i, ‖e i‖ ≤ (‖p.eval z‖ / A) * w i) ∧ (p.perturbLow e).IsRoot z) ↔
      ∀ i, e i = ((w i * ‖z‖ ^ i.val / A) • (-p.eval z)) / z ^ i.val := by
  intro A
  let t := -p.eval z
  let r := ‖t‖ / A
  let b (i : Fin n) := w i * ‖z‖ ^ i.val
  let v (i : Fin n) := e i * z ^ i.val
  have hb (i : Fin n) : 0 ≤ b i := mul_nonneg (hw i) (pow_nonneg (norm_nonneg z) _)
  have ht : ‖t‖ = ‖p.eval z‖ := norm_neg _
  have hsum : ∑ i, r * b i = ‖t‖ := by rw [← mul_sum]; exact div_mul_cancel₀ _ hA.ne'
  rw [root_iff]
  constructor
  · rintro ⟨he, H⟩ i
    have Hv : ∑ j, v j = t := H
    have hle (j : Fin n) : ‖v j‖ ≤ r * b j := by
      dsimp [v, b, r]; rw [norm_mul, norm_pow, ht, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he j) (pow_nonneg (norm_nonneg z) _)
    have htight : ∑ j, ‖v j‖ = ∑ j, r * b j := le_antisymm (sum_le_sum (fun j _ ↦ hle j))
      (by rw [hsum, ← Hv]; exact norm_sum_le ..)
    have hi := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) ↦ hle j)).mp htight i (mem_univ _)
    have hn : ‖∑ j, v j‖ = ∑ j, ‖v j‖ := by rw [Hv, htight, hsum]
    have hs := (sameRay_sum_right_of_pairwise (norm_sum_eq_iff_pairwise_sameRay.mp hn)
      (mem_univ i)).norm_smul_eq
    rw [Hv, hi] at hs
    apply (eq_div_iff (pow_ne_zero _ hz)).mpr
    change v i = (b i / A) • t
    by_cases ht₀ : t = 0
    · have hv₀ : v i = 0 := norm_eq_zero.mp (by simpa [r, ht₀] using hi)
      simp only [ht₀, smul_zero, hv₀]
    · have ht₁ : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ht₀).ne'
      have ha : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, r] at hs ⊢
      field_simp [ha, ht₁] at hs ⊢; linear_combination -hs
  · intro he
    have hv (i : Fin n) : v i = (b i / A) • t := (eq_div_iff (pow_ne_zero _ hz)).mp (he i)
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [he i, norm_div, norm_smul, Real.norm_of_nonneg (div_nonneg (hb i) hA.le), norm_neg,
        norm_pow]
      apply le_of_eq
      change (w i * ‖z‖ ^ i.val / A) * ‖p.eval z‖ / ‖z‖ ^ i.val = ‖p.eval z‖ / A * w i
      have ha : A ≠ 0 := hA.ne'
      field_simp [ha, pow_ne_zero i.val (norm_ne_zero_iff.mpr hz)]
    · change ∑ i, v i = t
      simp_rw [hv]; rw [← sum_smul, ← sum_div]; change (A / A) • t = t
      rw [div_self hA.ne', one_smul]

end Polynomial
