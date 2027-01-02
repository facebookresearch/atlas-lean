/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.PartialSumFourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

/-!
# Completion of primitive character sums

Subtract Fourier inversion at the endpoints of the interval. The constant
term drops out, and the remaining terms are bounded by a harmonic sum
using the chord estimate for sine on a quarter circle.
-/

open Finset

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

private lemma small_frequency (k : ZMod q) (hk : 2 * k.val ≤ q) :
    ‖1 - ZMod.stdAddChar k‖⁻¹ ≤ (q : ℝ) / 4 * (k.val : ℝ)⁻¹ := by
  by_cases hk0 : k = 0
  · simp [hk0, AddChar.map_zero_eq_one]
  have hk' : (0 : ℝ) < k.val := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero ((ZMod.val_eq_zero k).not.mpr hk0))
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  let t := Real.pi * (k.val : ℝ) / q
  have hpos : 0 < t := by unfold t; positivity
  have hle : t ≤ Real.pi / 2 := by
    rw [show t = Real.pi * (k.val / (q : ℝ)) by unfold t; ring, div_eq_mul_one_div Real.pi,
      mul_le_mul_iff_right₀ Real.pi_pos, div_le_div_iff₀ hq (by norm_num)]
    rw [one_mul, mul_comm]
    exact_mod_cast hk
  have he : ZMod.stdAddChar k = Complex.exp (Complex.I * ((2 * t : ℝ) : ℂ)) := by
    have h := ZMod.stdAddChar_coe (N := q) (k.val : ℤ)
    push_cast at h
    rw [ZMod.natCast_zmod_val] at h
    rw [h]
    unfold t
    push_cast
    congr 1
    ring
  have hlow : 4 * (k.val : ℝ) / q ≤ ‖1 - ZMod.stdAddChar k‖ := by
    rw [norm_sub_rev, he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      mul_div_cancel_left₀ _ (by norm_num)]
    calc
      _ = 2 * (2 / Real.pi * t) := by unfold t; field_simp; norm_num
      _ ≤ 2 * Real.sin t := by gcongr; exact Real.mul_le_sin hpos.le hle
      _ ≤ _ := le_abs_self _
  calc
    _ ≤ (4 * (k.val : ℝ) / q)⁻¹ := by gcongr
    _ = _ := by field_simp

private lemma frequency (k : ZMod q) :
    ‖1 - ZMod.stdAddChar k‖⁻¹ ≤ (q : ℝ) / 4 * ((k.val : ℝ)⁻¹ + ((-k).val : ℝ)⁻¹) := by
  by_cases hk : 2 * k.val ≤ q
  · exact (small_frequency k hk).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  have : NeZero k := ⟨by intro h; simp [h] at hk⟩
  have hneg : 2 * (-k).val ≤ q := by rw [ZMod.val_neg_of_ne_zero]; omega
  have h : ‖1 - ZMod.stdAddChar k‖ = ‖1 - ZMod.stdAddChar (-k)‖ := by
    rw [← one_mul ‖1 - ZMod.stdAddChar k‖, ← AddChar.norm_apply ZMod.stdAddChar (-k),
      ← norm_mul, mul_sub, mul_one, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one, norm_sub_rev]
  rw [h]
  exact (small_frequency _ hneg).trans (by gcongr; exact le_add_of_nonneg_left (by positivity))


private lemma sum_frequencies :
    ∑ k : ZMod q, ‖1 - ZMod.stdAddChar (-k)‖⁻¹ ≤ (q : ℝ) / 2 * (1 + Real.log q) := by
  have hv : ∑ k : ZMod q, (k.val : ℝ)⁻¹ ≤ 1 + Real.log q := by
    calc
      _ = ∑ i ∈ univ.image (ZMod.val (n := q)), (i : ℝ)⁻¹ :=
        (sum_image (f := fun i : ℕ => (i : ℝ)⁻¹) (ZMod.val_injective q).injOn).symm
      _ ≤ ∑ i ∈ Icc 0 q, (i : ℝ)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro i hi
        obtain ⟨k, -, rfl⟩ := mem_image.mp hi
        exact mem_Icc.mpr ⟨Nat.zero_le _, k.val_lt.le⟩
      _ = harmonic q := by
        rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, ← Icc_succ_left_eq_Ioc,
          harmonic_eq_sum_Icc]
        simp
      _ ≤ _ := harmonic_le_one_add_log _
  have hn : ∑ k : ZMod q, ((-k).val : ℝ)⁻¹ = ∑ k : ZMod q, (k.val : ℝ)⁻¹ :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k => (k.val : ℝ)⁻¹)
  apply (sum_le_sum (s := univ) (fun k _ => frequency (-k))).trans
  simp only [neg_neg, ← mul_sum, sum_add_distrib, hn]
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg q)]

variable {χ : DirichletCharacter ℂ q}

private lemma partial_difference (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (x y : ZMod q) :
    ‖χ.partialSum x - χ.partialSum y‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  let F := ZMod.dft χ.partialSum
  let e : ZMod q → ℂ := ZMod.stdAddChar
  have hinv (z : ZMod q) : χ.partialSum z = (q : ℂ)⁻¹ * ∑ k, e (k * z) * F k := by
    simpa only [F, e, smul_eq_mul, LinearEquiv.symm_apply_apply] using
      ZMod.invDFT_apply (ZMod.dft χ.partialSum) z
  have hterm (k : ZMod q) : ‖e (k * x) * F k - e (k * y) * F k‖ ≤
      2 * Real.sqrt q * ‖1 - e (-k)‖⁻¹ := by
    by_cases hk : k = 0
    · simp [hk, e, AddChar.map_zero_eq_one]
    have he : ‖e (k * x) - e (k * y)‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      norm_num [e, AddChar.norm_apply]
    rw [← sub_mul, norm_mul, show F k = _ from χ.dft_partialSum hχ hne k hk,
      norm_div, norm_mul, norm_gaussSum_stdAddChar hχ, div_eq_mul_inv, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul he (mul_le_of_le_one_left (by positivity) (χ⁻¹.norm_le_one _))
      (by positivity) (by norm_num)
  rw [hinv, hinv, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun k _ => hterm k))
    (inv_nonneg.mpr hq.le)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum_frequencies
    (by positivity : 0 ≤ 2 * Real.sqrt q)) (inv_nonneg.mpr hq.le)).trans
  exact le_of_eq (by field_simp)


/-- The Pólya–Vinogradov estimate. For a nontrivial primitive character
of positive level `q`, the sum over any interval has absolute value at most
`√q (1 + log q)`. -/
public theorem IsPrimitive.norm_interval_le (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (x : ZMod q) (H : ℕ) :
    ‖∑ i ∈ range H, χ (x + i)‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  let f (i : ℕ) := χ.partialSum (x + i - 1)
  have h (i : ℕ) : χ (x + i) = f (i + 1) - f i := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right,
      χ.partialSum_sub hne]
  simp_rw [h, sum_range_sub]
  exact partial_difference hχ hne _ _

end DirichletCharacter
