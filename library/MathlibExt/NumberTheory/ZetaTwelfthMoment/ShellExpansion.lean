/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.PairExpansion
public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Poisson
public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Geometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reassembling the off-diagonal from shells

For the pair of indices `n + h, n` the signs give `(-1)^h`. Its share in one band is
the sample of a normalized shell at `n/h`, with lattice weight `1/h`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Complex
open scoped Real ComplexConjugate

private lemma ratio {X h n : ℝ} (hx : 0 < X) (hh : 0 < h) (hn : 0 < n) :
    logRatio X⁻¹ (n / h / X) = (Real.log (n + h) - Real.log n) * X := by
  rw [logRatio_eq (by positivity) (by positivity),
    show 1 + X⁻¹ / (n / h / X) = (n + h) / n by field_simp,
    Real.log_div (by positivity) hn.ne', div_inv_eq_mul]

private lemma root {X h n : ℝ} (hx : 0 < X) (hh : 0 < h) (hn : 0 < n) :
    Real.sqrt (n / h / X * (n / h / X + X⁻¹)) = Real.sqrt (n + h) * Real.sqrt n / (h * X) := by
  rw [show n / h / X * (n / h / X + X⁻¹) = (n + h) * n / (h * X) ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma pair_term (T G t : ℝ) (n h : ℕ) :
    pair T G t (n + h) n = (-1 : ℂ) ^ h *
      ↑(cutoff (n / (32 * T)) * cutoff (((n : ℝ) + h) / (32 * T)) /
        (Real.sqrt (n + (h : ℝ)) * Real.sqrt n)) *
      window (G * (Real.log (n + (h : ℝ)) - Real.log n) / (2 * π)) *
      cexp (↑(t * (Real.log (n + (h : ℝ)) - Real.log n)) * I) := by
  have hsign : (-1 : ℂ) ^ (n + h) * (-1) ^ n = (-1) ^ h := by
    rw [add_comm, pow_add, mul_assoc, ← sq, pow_right_comm]
    simp
  have he : cexp (↑(t * Real.log (n + (h : ℝ))) * I) * conj (cexp (↑(t * Real.log n) * I)) =
      cexp (↑(t * (Real.log (n + (h : ℝ)) - Real.log n)) * I) := by
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ← Complex.exp_add]
    congr 1
    rw [mul_sub, ofReal_sub]
    ring
  rw [pair, term, term, Nat.cast_add, map_mul, mul_mul_mul_comm, he, coeff, coeff,
    map_mul, map_pow, map_neg, map_one, conj_ofReal, mul_mul_mul_comm ((-1 : ℂ) ^ (n + h)),
    hsign, Nat.cast_add, ← ofReal_mul, div_mul_div_comm]
  rw [show G * Real.log (n + (h : ℝ)) / (2 * π) - G * Real.log n / (2 * π) =
    G * (Real.log (n + (h : ℝ)) - Real.log n) / (2 * π) by ring]
  rw [mul_comm (cutoff ((n + (h : ℝ)) / (32 * T))) (cutoff (n / (32 * T)))]
  ring

private lemma pair_band {T X : ℝ} (hT : 0 < T) (hX : 0 < X) (G t : ℝ)
    {n h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    (band (n / (h : ℝ) / X) : ℂ) * pair T G t (n + h) n =
      (-1 : ℂ) ^ h * ((h : ℂ)⁻¹ * piece window X G (h * X / (32 * T)) t (n / (h : ℝ))) := by
  have hx : 0 < (h : ℝ) := by exact_mod_cast hh
  have hy : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : (h : ℝ) * X / (32 * T) * (n / (h : ℝ) / X) = n / (32 * T) := by field_simp
  have h₂ : (h : ℝ) * X / (32 * T) * (n / (h : ℝ) / X + X⁻¹) =
      (n + (h : ℝ)) / (32 * T) := by field_simp
  have h₃ (r d : ℝ) : r / X * (d * X) = r * d := by field_simp
  rw [pair_term, piece, weight, h₁, h₂, root hX hx hy, ratio hX hx hy, h₃, h₃]
  simp only [real_smul, ofReal_div, ofReal_inv, ofReal_mul, ofReal_natCast, div_div_eq_mul_div]
  have hz : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

private lemma absent {n h : ℕ} {G : ℝ} (hG : 1 ≤ G) (hn : 0 < n) (hh : 0 < h)
    (hx : (n : ℝ) / h ≤ G) (T t : ℝ) : pair T G t (n + h) n = 0 := by
  have hv : 0 < (h : ℝ) := by exact_mod_cast hh
  have hu : 0 < (n : ℝ) := by exact_mod_cast hn
  have hg := zero_lt_one.trans_le hG
  have hlog : (h : ℝ) / (n + (h : ℝ)) ≤ Real.log (n + (h : ℝ)) - Real.log n := by
    have he := Real.one_sub_inv_le_log_of_pos (show 0 < (n + (h : ℝ)) / n by positivity)
    rwa [Real.log_div (by positivity) hu.ne', show 1 - ((n + (h : ℝ)) / n)⁻¹ =
      (h : ℝ) / (n + (h : ℝ)) by field_simp; ring] at he
  have he : 1 / 2 ≤ G * ((h : ℝ) / (n + (h : ℝ))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hv] at hx
    linarith [mul_le_mul_of_nonneg_right hG hv.le]
  have hw : window (G * (Real.log (n + (h : ℝ)) - Real.log n) / (2 * π)) = 0 := by
    apply window_zero
    refine (le_trans ?_ (le_abs_self _))
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four, mul_le_mul_of_nonneg_left hlog hg.le]
  rw [pair_term, hw, mul_zero, zero_mul]

private lemma telescope {G x : ℝ} (hG : 0 < G) (hx : 0 < x) (K : ℕ) :
    ∑ j ∈ range K, band (x / scale G j) = cutoff (x / scale G K) - cutoff (x / scale G 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hp : 0 < scale G K := by unfold scale; positivity
    have he : x / scale G K / 2 = x / scale G (K + 1) := by
      rw [div_div, show scale G (K + 1) = scale G K * 2 by unfold scale; rw [pow_succ]; ring]
    rw [sum_range_succ, ih, band, ite_eq_left (div_pos hx hp), he]
    ring

private lemma split_pair {T G : ℝ} {K n h : ℕ} (hT : 0 < T) (hG : 1 ≤ G)
    (hK : 64 * T ≤ scale G K) (hn : n ∈ Icc 1 ⌊64 * T⌋₊) (hh : h ∈ Icc 1 ⌊64 * T⌋₊) (t : ℝ) :
    pair T G t (n + h) n = ∑ j ∈ range K, (-1 : ℂ) ^ h * ((h : ℂ)⁻¹ *
      piece window (scale G j) G (h * scale G j / (32 * T)) t (n / (h : ℝ))) := by
  have hg := zero_lt_one.trans_le hG
  have hg' (j) : 0 < scale G j := by unfold scale; positivity
  have hn' := (mem_Icc.mp hn).1
  have hh' := (mem_Icc.mp hh).1
  have hx : 0 < (n : ℝ) / h := by positivity
  simp_rw [← pair_band hT (hg' _) G t hn' hh']
  rw [← sum_mul, ← ofReal_sum, telescope hg hx]
  rcases le_or_gt ((n : ℝ) / h) G with he | he
  · rw [absent hG hn' hh' he, mul_zero]
  have hu : (n : ℝ) / h ≤ scale G K := by
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh'
    have h2 := (Nat.le_floor_iff (by positivity : 0 ≤ 64 * T)).mp (mem_Icc.mp hn).2
    exact (div_le_self (by positivity) h1).trans (h2.trans hK)
  have h₁ : cutoff (n / (h : ℝ) / scale G K) = 1 :=
    cutoff_one (by rw [abs_of_pos (div_pos hx (hg' _)), div_le_iff₀ (hg' _), one_mul]; exact hu)
  have h₂ : cutoff (n / (h : ℝ) / scale G 0) = 0 := by
    apply cutoff_zero
    rw [abs_of_pos (div_pos hx (hg' _)), le_div_iff₀ (hg' _), scale, pow_zero, one_mul]
    linarith
  rw [h₁, h₂, sub_zero, ofReal_one, one_mul]

/-- The sum of positive-difference terms equals the sum of the sampled shells at
scales starting with `G/2` and ending just before `scale G K`, provided `T > 0`, `G ≥ 2`,
and `scale G K ≥ 64 T`. -/
public theorem pairs_eq_shells {T G : ℝ} {K : ℕ} (hT : 0 < T) (hG : 2 ≤ G)
    (hK : 64 * T ≤ scale G K) (t : ℝ) :
    (∑ h ∈ Icc 1 ⌊64 * T⌋₊, ∑ n ∈ Icc 1 ⌊64 * T⌋₊, pair T G t (n + h) n) =
      ∑ j ∈ range K, shellSum window T (scale G j) G t := by
  let S := Icc 1 ⌊64 * T⌋₊
  have hx (j) : 1 ≤ scale G j := by linarith [scale_ge (by linarith : 0 < G) j]
  calc
    _ = ∑ h ∈ S, ∑ j ∈ range K, (-1 : ℂ) ^ h * samples window T (scale G j) G t h := by
      refine sum_congr rfl fun h hh ↦ ?_
      simp_rw [samples, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun n hn ↦ split_pair hT (by linarith) hK hn hh t
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      have hs : ⌊64 * T / scale G j⌋₊ ≤ ⌊64 * T⌋₊ :=
        Nat.floor_mono (div_le_self (by positivity) (hx j))
      unfold shellSum
      symm
      refine sum_subset (Icc_subset_Icc le_rfl hs) ?_
      intro h hh hm
      have he : ⌊64 * T / scale G j⌋₊ < h :=
        lt_of_not_ge fun h' ↦ hm (mem_Icc.mpr ⟨(mem_Icc.mp hh).1, h'⟩)
      rw [samples_zero window hT (zero_lt_one.trans_le (hx j)) he, mul_zero]

end MetaMathlibExt.ZetaTwelfthMoment
