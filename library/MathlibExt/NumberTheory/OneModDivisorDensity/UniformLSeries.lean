/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith

/-!
# An upper bound for a nonprincipal Dirichlet series

On the real axis to the right of one, cancellation on complete periods bounds the series
uniformly in terms of the logarithm of its modulus.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset Real Filter
open scoped Topology LSeries.notation

private theorem char_period_sum {m : ℕ} (hm : 0 < m) {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) :
    ∑ r ∈ range m, χ r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [← Fin.sum_univ_eq_sum_range]
  convert MulChar.sum_eq_zero_of_ne_one hχ using 1
  apply sum_congr rfl
  intro r _
  apply congrArg χ
  exact Fin.ext (Nat.mod_eq_of_lt r.isLt)

private noncomputable def weight (σ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-σ)

private theorem weight_le {σ : ℝ} (hσ : 0 ≤ σ) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    weight σ j ≤ weight σ i :=
  rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr hij) (neg_nonpos.mpr hσ)

private theorem block_le {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {χ : DirichletCharacter ℂ m}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖∑ r ∈ range m, ((weight σ (k * m + r) : ℝ) : ℂ) * χ (k * m + r : ℕ)‖ ≤
      m * (weight σ (k * m) - weight σ ((k + 1) * m)) := by
  let b := weight σ ((k + 1) * m)
  have hzero : ∑ r ∈ range m, (b : ℂ) * χ r = 0 := by
    rw [← mul_sum, char_period_sum hm hχ, mul_zero]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  rw [← sub_zero (∑ r ∈ range m, _), ← hzero, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show (∑ _ ∈ range m, (weight σ (k * m) - b)) =
    m * (weight σ (k * m) - weight σ ((k + 1) * m)) by simp only [b, sum_const, card_range,
      nsmul_eq_mul]).le
  apply sum_le_sum
  intro r hr
  have hrm := mem_range.mp hr
  have hlo : k * m ≤ k * m + r := Nat.le_add_right ..
  have hhi : k * m + r ≤ (k + 1) * m := by rw [Nat.add_mul, one_mul]; omega
  have hx := weight_le hσ (Nat.mul_pos hk hm) hlo
  have hy := weight_le hσ (Nat.lt_of_lt_of_le (Nat.mul_pos hk hm) hlo) hhi
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hy)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hy) (χ.norm_le_one r)).trans (sub_le_sub_right hx b)

private theorem weight_le_inv {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) : weight σ n ≤ (n : ℝ)⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weight, Real.zero_rpow (by linarith : -σ ≠ 0)]
  · rw [weight, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn))
      (by linarith)

private theorem first_block_le (m : ℕ) (χ : DirichletCharacter ℂ m) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖∑ r ∈ range m, ((weight σ r : ℝ) : ℂ) * χ r‖ ≤ harmonic m := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r ∈ range m, (r : ℝ)⁻¹ := by
      apply sum_le_sum
      intro r _
      have hpos : 0 ≤ weight σ r := rpow_nonneg (Nat.cast_nonneg _) _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact (mul_le_of_le_one_right hpos (χ.norm_le_one r)).trans (weight_le_inv hσ r)
    _ ≤ ∑ r ∈ range (m + 1), (r : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_succ _)) (fun _ _ _ ↦ by positivity)
    _ = (harmonic m : ℝ) := by
      rw [Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le m), sum_cons,
        harmonic_eq_sum_Icc]
      simp only [Nat.cast_zero, inv_zero, zero_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rfl

private theorem partial_blocks_le {m : ℕ} (hm : 0 < m) {χ : DirichletCharacter ℂ m}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 ≤ σ) (k : ℕ) :
    ‖∑ n ∈ range ((k + 1) * m), ((weight σ n : ℝ) : ℂ) * χ n‖ ≤
      harmonic m + m * (weight σ m - weight σ ((k + 1) * m)) := by
  induction k with
  | zero => simpa using first_block_le m χ hσ
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add]
    apply (norm_add_le _ _).trans
    apply (add_le_add ih (block_le hm (Nat.succ_pos k) hχ (zero_le_one.trans hσ))).trans_eq
    rw [Nat.add_mul (k + 1) 1, one_mul]
    ring

/-- **Uniform upper bound for a nonprincipal Dirichlet series.** If $m\ge2$ and $\chi$ is a
nonprincipal complex Dirichlet character modulo $m$, then $|L(\sigma,\chi)|\le 2+\log m$
for every real $\sigma>1$. -/
public theorem norm_LSeries_le_log {m : ℕ} (hm : 2 ≤ m) {χ : DirichletCharacter ℂ m}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) : ‖L ↗χ (σ : ℂ)‖ ≤ 2 + log m := by
  have hm0 : 0 < m := by omega
  have hs : 1 < (σ : ℂ).re := hσ
  let f := dirichletSummandHom χ (Complex.ne_zero_of_one_lt_re hs)
  have hf (n : ℕ) : f n = ((weight σ n : ℝ) : ℂ) * χ n := by
    rw [weight, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.ofReal_natCast]
    exact mul_comm ..
  have ht := (summable_dirichletSummand χ hs).of_norm.hasSum.tendsto_sum_nat
  have htop : Tendsto (fun k : ℕ ↦ (k + 1) * m) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hm0)) tendsto_id
  rw [← tsum_dirichletSummand χ hs]
  apply le_of_tendsto (ht.comp htop).norm
  filter_upwards with k
  change ‖∑ n ∈ range ((k + 1) * m), f n‖ ≤ _
  simp_rw [hf]
  apply (partial_blocks_le hm0 hχ hσ.le k).trans
  have hpos : 0 ≤ weight σ ((k + 1) * m) := rpow_nonneg (Nat.cast_nonneg _) _
  have hmul := mul_le_mul_of_nonneg_left (weight_le_inv hσ.le m) (Nat.cast_nonneg m)
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0.ne')] at hmul
  nlinarith [harmonic_le_one_add_log m, mul_nonneg (Nat.cast_nonneg m) hpos]

end MathlibExt.NumberTheory.OneModDivisorDensity
