/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Oscillation
public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Grouping
import MathlibExt.Analysis.Fourier.Scaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sampling the shells on a lattice

For index difference `h`, the normalized sample spacing is `1 / h`. The two index cutoffs
truncate the spatial sum, but they are identically one on the shell whenever `h` divides
a nonzero frequency in the retained band.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset
open scoped FourierTransform SchwartzMap

private lemma scaled_poisson (f : 𝓢(ℝ, ℂ)) {h : ℝ} (hh : 0 < h) :
    (h : ℂ)⁻¹ * (∑' n : ℤ, f (n / h)) = ∑' k : ℤ, 𝓕 (⇑f) (h * k) := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ h⁻¹ * x
      invFun := fun x ↦ h * x
      map_add' := fun x y ↦ mul_add _ _ _
      map_smul' := fun x y ↦ by simp [mul_left_comm]
      left_inv := fun x ↦ mul_inv_cancel_left₀ hh.ne' x
      right_inv := fun x ↦ inv_mul_cancel_left₀ hh.ne' x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hp := F.tsum_eq_tsum_fourier 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one,
    SchwartzMap.fourier_coe] at hp
  have hF : (⇑F) = fun x ↦ f (h⁻¹ * x) := rfl
  rw [hF] at hp
  have he (n : ℤ) : f (n / h) = F n := by rw [hF, div_eq_mul_inv, mul_comm]
  simp_rw [he, hF]
  rw [hp, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [Real.fourier_comp_mul_left_of_pos _ (inv_pos.mpr hh), div_inv_eq_mul, mul_comm (k : ℝ),
    Complex.ofReal_inv, inv_inv, smul_eq_mul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hh.ne')]

variable (A : 𝓢(ℝ, ℂ)) {T X : ℝ} {h : ℕ}

/-- The normalized spatial sum over positive indices at index difference `h`. -/
@[expose] public def samples (T X G t : ℝ) (h : ℕ) : ℂ :=
  (h : ℂ)⁻¹ * ∑ n ∈ Icc 1 ⌊64 * T⌋₊, piece A X G (h * X / (32 * T)) t (n / (h : ℝ))

/-- For a Schwartz function `A`, `T, X > 0` and a positive integer `h`, the normalized
sample sum equals the sum of the Fourier transform of `piece A X G (h X / (32 T)) t` over
frequencies `h k` for all integers `k`. -/
public lemma samples_poisson (hT : 0 < T) (hX : 0 < X) (hh : 0 < h) (G t : ℝ) :
    samples A T X G t h =
      ∑' k : ℤ, 𝓕 (piece A X G (h * X / (32 * T)) t) (((h : ℤ) * k : ℤ) : ℝ) := by
  have hhr : 0 < (h : ℝ) := by exact_mod_cast hh
  let d := h * X / (32 * T)
  let f := shell A hX G d t
  let N := ⌊64 * T⌋₊
  have hz (n : ℤ) (hn : n ∉ (Icc 1 N).image (fun i : ℕ ↦ (i : ℤ))) : f (n / (h : ℝ)) = 0 := by
    rcases le_or_gt n 0 with h0 | h0
    · have hr : (n : ℝ) ≤ 0 := by exact_mod_cast h0
      exact piece_zero A hX _ _ _ (Or.inl ((div_nonpos_of_nonpos_of_nonneg hr hhr.le).trans hX.le))
    have hne : N < n.toNat := by
      by_contra! hm
      exact hn (mem_image.mpr ⟨n.toNat, mem_Icc.mpr ⟨by omega, hm⟩, by omega⟩)
    have hlt : 64 * T < (n : ℝ) := by
      have hi : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg h0.le
      rw [← hi]
      exact (Nat.floor_lt (by positivity)).mp hne
    have hc : cutoff (d * (n / (h : ℝ) / X)) = 0 := by
      apply cutoff_zero
      rw [show d * (n / (h : ℝ) / X) = n / (32 * T) by unfold d; field_simp]
      exact (le_abs_self _).trans' ((le_div_iff₀ (by positivity)).mpr (by linarith))
    change piece A X G d t _ = 0
    simp [piece, weight, hc]
  have he := scaled_poisson f hhr
  rw [tsum_eq_sum hz, sum_image (by intro i _ j _ hij; exact Int.ofNat_injective hij)] at he
  simp only [Int.cast_natCast, Complex.ofReal_natCast] at he
  simp only [Int.cast_mul, Int.cast_natCast]
  exact he

/-- For `T, X > 0` and a natural number `h > ⌊64 T / X⌋`, the normalized sample sum
vanishes for every Schwartz function `A` and all real `G, t`. -/
public lemma samples_zero (hT : 0 < T) (hX : 0 < X) (hh : ⌊64 * T / X⌋₊ < h) (G t : ℝ) :
    samples A T X G t h = 0 := by
  have hd : 2 < (h : ℝ) * X / (32 * T) := by
    have hb := (Nat.floor_lt (by positivity : 0 ≤ 64 * T / X)).mp hh
    rw [div_lt_iff₀ hX] at hb
    rw [lt_div_iff₀ (by positivity)]
    linarith
  unfold samples
  rw [sum_eq_zero, mul_zero]
  intro n _
  rcases le_or_gt ((n : ℝ) / h) X with hm | hm
  · exact piece_zero A hX _ _ _ (Or.inl hm)
  have hu : 1 ≤ (n : ℝ) / h / X := (one_le_div hX).mpr hm.le
  have hc := cutoff_zero (le_trans (show (2 : ℝ) ≤ h * X / (32 * T) * (n / (h : ℝ) / X) by
    nlinarith) (le_abs_self _))
  simp [piece, weight, hc]

/-- For `T > 0`, `X ≥ 2` and a natural number `h ≤ 10 T / X²`, replacing the cutoff
parameter `h X / (32 T)` by zero leaves `piece` unchanged for every Schwartz function `A`
and all real `G, t`. -/
public lemma piece_plateau (hT : 0 < T) (hX : 2 ≤ X)
    (hh : (h : ℝ) ≤ 10 * T / X ^ 2) (G t : ℝ) :
    piece A X G (h * X / (32 * T)) t = piece A X G 0 t := by
  funext x
  have hx : 0 < X := by linarith
  by_cases he : x ≤ X ∨ 4 * X ≤ x
  · rw [piece_zero A hx _ _ _ he, piece_zero A hx _ _ _ he]
  push Not at he
  have hpos := hx.trans he.1
  have h1 : (h : ℝ) * (x + 1) ≤ 32 * T := by
    rw [le_div_iff₀ (by positivity)] at hh
    have h2 : (h : ℝ) * (x + 1) ≤ h * (5 * X) := by gcongr; linarith [he.2]
    have h3 : 2 * ((h : ℝ) * X) ≤ h * X ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hX (show 0 ≤ h * X by positivity)]
    linarith
  have hc : cutoff (h * X / (32 * T) * (x / X + X⁻¹)) = 1 := by
    apply cutoff_one
    rw [show (h : ℝ) * X / (32 * T) * (x / X + X⁻¹) = h * (x + 1) / (32 * T) by
      field_simp, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    exact h1
  have hc' : cutoff (h * X / (32 * T) * (x / X)) = 1 := by
    apply cutoff_one
    rw [show (h : ℝ) * X / (32 * T) * (x / X) = h * x / (32 * T) by field_simp,
      abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have h0 : cutoff 0 = 1 := cutoff_one (by simp)
  simp only [piece, weight, hc, hc', zero_mul, h0]

end MetaMathlibExt.ZetaTwelfthMoment
