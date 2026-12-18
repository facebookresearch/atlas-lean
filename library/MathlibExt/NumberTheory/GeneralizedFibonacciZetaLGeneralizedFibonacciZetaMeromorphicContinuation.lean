/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedFibonacciZeta
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Meromorphic continuation of the ℓ-generalized Fibonacci zeta function

This module proves `MetaMathlibExt.lGeneralizedFibonacciZeta_meromorphicContinuation`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Complex Finset
open scoped BigOperators Topology

section Helpers

open Polynomial

private lemma characteristic_degree (ℓ : ℕ) :
    (lGeneralizedFibonacciCharacteristic ℓ).degree = ℓ := by
  have h : (∑ i ∈ range ℓ, (X : ℂ[X]) ^ i).degree < ℓ :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_natCast ℓ)).mpr
      fun i hi => by simpa using (Finset.mem_range.mp hi))
  rw [lGeneralizedFibonacciCharacteristic, degree_sub_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma characteristic_ne_zero (ℓ : ℕ) :
    lGeneralizedFibonacciCharacteristic ℓ ≠ 0 := by
  intro h
  have := characteristic_degree ℓ
  simp [h] at this

private lemma mem_characteristic_roots {ℓ : ℕ} {z : ℂ} :
    z ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots ↔
      z ^ ℓ = ∑ i ∈ range ℓ, z ^ i := by
  rw [mem_roots (characteristic_ne_zero ℓ), IsRoot.def]
  simp [lGeneralizedFibonacciCharacteristic, eval_finsetSum, sub_eq_zero]

private lemma root_ne_zero {ℓ : ℕ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ^ ℓ = ∑ i ∈ range ℓ, z ^ i) : z ≠ 0 := by
  rintro rfl
  have hh : (∑ i ∈ range ℓ, (0 : ℂ) ^ i) = 1 := by
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · simp [hℓ]
  simp [hh, zero_pow hℓ.ne'] at hz

private lemma root_inv_sum {ℓ : ℕ} {z : ℂ} (hz : z ^ ℓ = ∑ i ∈ range ℓ, z ^ i)
    (hn : z ≠ 0) : ∑ i ∈ range ℓ, z⁻¹ ^ (i + 1) = 1 := by
  apply (mul_left_inj' (pow_ne_zero ℓ hn)).mp
  calc
    _ = ∑ i ∈ range ℓ, z ^ (ℓ - 1 - i) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      calc
        _ = z⁻¹ ^ (i + 1) * (z ^ (i + 1) * z ^ (ℓ - 1 - i)) := by
          rw [← pow_add, show i + 1 + (ℓ - 1 - i) = ℓ by omega]
        _ = _ := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]
    _ = ∑ i ∈ range ℓ, z ^ i := sum_range_reflect (fun i => z ^ i) ℓ
    _ = 1 * z ^ ℓ := by rw [one_mul, hz]

private lemma other_root_norm_lt {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 1 < α)
    (ha : (α : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (α : ℂ) ^ i) {z : ℂ}
    (hz : z ^ ℓ = ∑ i ∈ range ℓ, z ^ i) (hne : z ≠ (α : ℂ)) : ‖z‖ < α := by
  by_contra! h
  have hα0 : 0 < α := by positivity
  have hz0 := root_ne_zero hℓ hz
  have hp := root_inv_sum ha (ofReal_ne_zero.mpr hα0.ne')
  have hq := root_inv_sum hz hz0
  have hp' : ∑ i ∈ range ℓ, α⁻¹ ^ (i + 1) = 1 := by
    exact_mod_cast hp
  have hterm (i : ℕ) : (z⁻¹ ^ (i + 1)).re ≤ α⁻¹ ^ (i + 1) := by
    calc
      _ ≤ ‖z⁻¹ ^ (i + 1)‖ := re_le_norm _
      _ = ‖z‖⁻¹ ^ (i + 1) := by rw [norm_pow, norm_inv]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (inv_anti₀ hα0 h) _
  have heq : (z⁻¹).re = α⁻¹ := by
    apply le_antisymm (by simpa using hterm 0)
    by_contra! hc
    have hh := sum_lt_sum (fun i _ => hterm i)
      ⟨0, mem_range.mpr hℓ, by simpa using hc⟩
    have hs : (∑ i ∈ range ℓ, (z⁻¹ ^ (i + 1)).re) = 1 := by
      change (∑ i ∈ range ℓ, reAddGroupHom (z⁻¹ ^ (i + 1))) = 1
      rw [← map_sum, hq]
      rfl
    rw [hp', hs] at hh
    simp at hh
  have hni : ‖z⁻¹‖ ≤ α⁻¹ := by rw [norm_inv]; exact inv_anti₀ hα0 h
  have him : (z⁻¹).im = 0 :=
    abs_re_eq_norm.mp (by
      rw [heq, abs_of_nonneg (by positivity)]
      exact (le_antisymm hni (heq ▸ re_le_norm (z⁻¹))).symm)
  apply hne
  have hh : z⁻¹ = ((α : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv]
    exact Complex.ext (by simpa using heq) (by simpa using him)
  simpa using congrArg Inv.inv hh

private lemma characteristic_trinomial (ℓ : ℕ) :
    (lGeneralizedFibonacciCharacteristic ℓ) * (X - 1) =
      X ^ (ℓ + 1) - C (2 : ℂ) * X ^ ℓ + 1 := by
  rw [lGeneralizedFibonacciCharacteristic, sub_mul, geom_sum_mul, pow_succ]
  simp only [map_ofNat]
  ring

-- A repeated root of the characteristic polynomial would be a positive real root.
private lemma characteristic_simple {ℓ : ℕ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : IsRoot (lGeneralizedFibonacciCharacteristic ℓ) z) :
    ¬ IsRoot (lGeneralizedFibonacciCharacteristic ℓ).derivative z := by
  have he := mem_characteristic_roots.mp ((mem_roots (characteristic_ne_zero ℓ)).mpr hz)
  have hz0 := root_ne_zero hℓ he
  intro hd
  have hd' := congrArg (fun Q : ℂ[X] => Q.derivative.eval z) (characteristic_trinomial ℓ)
  simp only [derivative_mul, eval_add, eval_mul, IsRoot.def] at hd' hz hd
  rw [hz, hd] at hd'
  simp only [zero_mul, add_zero, derivative_add, derivative_sub, derivative_one,
    derivative_X_pow, derivative_C_mul, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
    eval_zero, Nat.cast_add, Nat.cast_one] at hd'
  have hlin : ((ℓ : ℂ) + 1) * z = 2 * (ℓ : ℂ) := by
    have hpow : z ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hz0
    have hh : z ^ ℓ = z ^ (ℓ - 1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
    simp only [Nat.add_sub_cancel] at hd'
    rw [hh] at hd'
    apply (mul_left_inj' hpow).mp
    linear_combination -hd'
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hzpos : ∃ x : ℝ, 0 < x ∧ z = (x : ℂ) := by
    refine ⟨2 * (ℓ : ℝ) / ((ℓ : ℝ) + 1), by positivity, ?_⟩
    push_cast
    apply (eq_div_iff (by exact_mod_cast (show (ℓ : ℝ) + 1 ≠ 0 by positivity))).mpr
    simpa only [mul_comm z] using hlin
  obtain ⟨x, hx, rfl⟩ := hzpos
  have hp : x ^ ℓ = ∑ i ∈ range ℓ, x ^ i := by exact_mod_cast he
  simp only [lGeneralizedFibonacciCharacteristic, derivative_sub, derivative_sum,
    derivative_X_pow, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    sub_eq_zero] at hd
  have hdR : (ℓ : ℝ) * x ^ (ℓ - 1) = ∑ i ∈ range ℓ, (i : ℝ) * x ^ (i - 1) := by
    exact_mod_cast hd
  have hm (i : ℕ) : (i : ℝ) * x ^ (i - 1) * x = i * x ^ i := by
    cases i with
    | zero => simp
    | succ i => simp [mul_assoc, ← pow_succ]
  have hdR' := congrArg (· * x) hdR
  simp only [sum_mul, hm, hp, mul_sum] at hdR'
  have hlt : ∑ i ∈ range ℓ, (i : ℝ) * x ^ i < ∑ i ∈ range ℓ, (ℓ : ℝ) * x ^ i := by
    apply sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (by positivity)
    · exact ⟨0, mem_range.mpr hℓ, by simpa using hl⟩
  linarith

private lemma characteristic_card (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset.card = ℓ := by
  let P := lGeneralizedFibonacciCharacteristic ℓ
  have hs : P.Splits := IsAlgClosed.splits _
  have hnd : P.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! h
    obtain ⟨hz, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot
      (characteristic_ne_zero ℓ)).mp h
    exact characteristic_simple hℓ hz hd
  rw [Multiset.toFinset_card_of_nodup hnd, ← hs.natDegree_eq_card_roots]
  exact natDegree_eq_of_degree_eq_some (characteristic_degree ℓ)


private lemma recurrence_nonneg {ℓ : ℕ} {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) (n : ℤ) (hn : 2 - (ℓ : ℤ) ≤ n) :
    0 ≤ F n := by
  obtain h | rfl | h := lt_trichotomy n 1
  · simp [hF.1 n hn h]
  · simp [hF.2.1]
  · rw [hF.2.2 n h]
    apply sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    exact recurrence_nonneg hF _ (by omega)
termination_by n.toNat
decreasing_by omega

private noncomputable def rootWeight (R : Finset ℂ) (β : ℂ) : ℂ :=
  (∏ γ ∈ R.erase β, (β - γ))⁻¹

private lemma rootWeight_ne_zero {R : Finset ℂ} (β : ℂ) : rootWeight R β ≠ 0 := by
  apply inv_ne_zero
  exact prod_ne_zero_iff.mpr fun γ hγ => sub_ne_zero.mpr (ne_of_mem_erase hγ).symm

private lemma recurrence_root_sum {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) (n : ℕ) :
    (F ((n : ℤ) + 2 - (ℓ : ℤ)) : ℂ) =
      ∑ β ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset,
        rootWeight (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset β * β ^ n := by
  let R := (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset
  change _ = ∑ β ∈ R, rootWeight R β * β ^ n
  have hR : R.card = ℓ := characteristic_card ℓ (by omega)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < ℓ
    -- Interpolation gives the initial values by taking the top coefficient.
    · have hp : (X ^ n : ℂ[X]).degree < R.card := by
        rw [degree_X_pow, hR]
        exact_mod_cast hn
      have hh := Lagrange.coeff_eq_sum (fun _ _ _ _ h => h : Set.InjOn id (R : Set ℂ)) hp
      simp only [hR, coeff_X_pow, eval_pow, eval_X, id_eq] at hh
      have hsum : (∑ β ∈ R, rootWeight R β * β ^ n) =
        ∑ β ∈ R, β ^ n / ∏ γ ∈ R.erase β, (β - γ) := by
        simp only [rootWeight, div_eq_mul_inv, mul_comm]
      rw [hsum, ← hh]
      · split_ifs with heq
        · have hn' : (n : ℤ) + 2 - (ℓ : ℤ) = 1 := by omega
          simp [hn', hF.2.1]
        · rw [hF.1 _ (by omega) (by omega), Int.cast_zero]
    · let m := n - ℓ
      have hm : m + ℓ = n := by dsimp [m]; omega
      have hshift (i : ℕ) (hi : i ∈ range ℓ) :
          (n : ℤ) + 2 - (ℓ : ℤ) - 1 - (i : ℤ) =
            ((m + (ℓ - 1 - i) : ℕ) : ℤ) + 2 - (ℓ : ℤ) := by
        have hi' := mem_range.mp hi
        omega
      rw [hF.2.2 _ (by omega), Int.cast_sum]
      calc
        _ = ∑ i ∈ range ℓ, ∑ β ∈ R, rootWeight R β * β ^ (m + (ℓ - 1 - i)) := by
          apply sum_congr rfl
          intro i hi
          have hi' := mem_range.mp hi
          rw [hshift i hi, ih _ (by omega)]
        _ = ∑ β ∈ R, rootWeight R β * β ^ n := by
          rw [sum_comm]
          apply sum_congr rfl
          intro β hβ
          rw [sum_range_reflect (fun i => rootWeight R β * β ^ (m + i)), ← hm, pow_add,
            mem_characteristic_roots.mp (Multiset.mem_toFinset.mp hβ), mul_sum, mul_sum]
          exact sum_congr rfl fun i _ => by rw [pow_add]

private lemma recurrence_dominant {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) {α : ℝ} (hα : 1 < α)
    (ha : α ^ ℓ = ∑ i ∈ range ℓ, α ^ i) :
    ∃ (d : ℝ) (c : ℂ → ℂ), 0 < d ∧
      ∀ j : ℕ, (F ((j : ℤ) + 1) : ℂ) = (d : ℂ) * (α : ℂ) ^ j +
        ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, c β * β ^ j := by
  let R := (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset
  let B := lGeneralizedFibonacciOtherRoots ℓ α
  let c : ℂ → ℂ := fun β => rootWeight R β * β ^ (ℓ - 1)
  have ha0 : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have ha' : (α : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (α : ℂ) ^ i := by exact_mod_cast ha
  have hmem : (α : ℂ) ∈ R := Multiset.mem_toFinset.mpr (mem_characteristic_roots.mpr ha')
  have hsum (j : ℕ) : (F ((j : ℤ) + 1) : ℂ) = c α * (α : ℂ) ^ j +
      ∑ β ∈ B, c β * β ^ j := by
    have hj : ((ℓ - 1 + j : ℕ) : ℤ) + 2 - (ℓ : ℤ) = (j : ℤ) + 1 := by omega
    change _ = c α * (α : ℂ) ^ j + ∑ β ∈ R.erase (α : ℂ), c β * β ^ j
    rw [add_sum_erase R (fun β => c β * β ^ j) hmem]
    simpa only [hj, c, pow_add, mul_assoc] using recurrence_root_sum hℓ hF (ℓ - 1 + j)
  have hnorm (β : ℂ) (hβ : β ∈ B) : ‖β / (α : ℂ)‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < α),
      div_lt_one (by positivity)]
    exact other_root_norm_lt (by omega) hα ha'
      (mem_characteristic_roots.mp (Multiset.mem_toFinset.mp (mem_of_mem_erase hβ)))
      (ne_of_mem_erase hβ)
  have ht : Tendsto (fun j : ℕ => (F ((j : ℤ) + 1) : ℂ) / (α : ℂ) ^ j)
      atTop (𝓝 (c α)) := by
    have h0 : Tendsto (fun j : ℕ => ∑ β ∈ B, c β * (β / (α : ℂ)) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum B fun β hβ =>
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hnorm β hβ)).const_mul (c β))
    have hh := h0.const_add (c α)
    simp only [add_zero] at hh
    refine hh.congr fun j => ?_
    rw [hsum, add_div, sum_div, mul_div_cancel_right₀ _ (pow_ne_zero _ ha0)]
    simp only [div_pow, mul_div_assoc]
  have hpos : 0 ≤ (c α).re := by
    refine ge_of_tendsto (continuous_re.continuousAt.tendsto.comp ht) (Eventually.of_forall ?_)
    intro j
    have hj := recurrence_nonneg hF ((j : ℤ) + 1) (by omega)
    change 0 ≤ ((F ((j : ℤ) + 1) : ℂ) / (α : ℂ) ^ j).re
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    exact div_nonneg (by exact_mod_cast hj) (by positivity)
  have him : (c α).im = 0 := by
    apply tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp ht)
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
    ext j
    rw [Function.comp_apply, ← Complex.ofReal_intCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, ofReal_im]
  have hc : ((c α).re : ℂ) = c α := Complex.ext rfl (by simpa using him.symm)
  refine ⟨(c α).re, c, hpos.lt_of_ne' ?_, fun j => by simpa only [hc] using hsum j⟩
  have hne : c α ≠ 0 := mul_ne_zero (rootWeight_ne_zero _) (pow_ne_zero _ ha0)
  exact fun h => hne (by rw [← hc, h, ofReal_zero])


private lemma recurrence_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) (j : ℕ) : 0 < F ((j : ℤ) + 1) := by
  induction j with
  | zero => simp [hF.2.1]
  | succ j ih =>
    rw [hF.2.2 _ (by omega)]
    apply lt_of_lt_of_le ih
    convert single_le_sum (f := fun i : ℕ => F (((j + 1 : ℕ) : ℤ) + 1 - 1 - (i : ℤ)))
      (fun i hi => recurrence_nonneg hF _ (by have := mem_range.mp hi; omega))
      (mem_range.mpr (by omega : 0 < ℓ)) using 1
    simp

private lemma choose_step (s : ℂ) (k : ℕ) :
    Ring.choose (-s) (k + 1) = Ring.choose (-s) k * (-s - (k : ℂ)) / (k + 1) := by
  have h := Ring.choose_smul_choose (-s) (n := k + 1) (k := k) (by omega)
  rw [Nat.choose_succ_self_right, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel_left, Ring.choose_one_right] at h
  exact (eq_div_iff (by exact_mod_cast (Nat.succ_ne_zero k))).mpr (by
    rw [mul_comm]
    exact h)

private lemma differentiable_choose (k : ℕ) :
    Differentiable ℂ (fun (s : ℂ) => Ring.choose (-s) k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [choose_step]
    exact (ih.mul (differentiable_id.neg.sub_const _)).div_const _

private lemma norm_choose_le {s : ℂ} {M : ℝ} (hM : 1 ≤ M) (hs : ‖s‖ ≤ M) (k : ℕ) :
    ‖Ring.choose (-s) k‖ ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [choose_step, norm_div, norm_mul, ← Nat.cast_one, ← Nat.cast_add,
      norm_natCast, Nat.cast_add, Nat.cast_one, div_le_iff₀ (by positivity), pow_succ]
    have h : ‖-s - (k : ℂ)‖ ≤ M * ((k : ℝ) + 1) := by
      calc
        _ ≤ M + k := by simpa using (norm_sub_le (-s) (k : ℂ)).trans (by simpa using hs)
        _ ≤ _ := by nlinarith
    rw [mul_assoc]
    exact mul_le_mul ih h (norm_nonneg _) (by positivity)

private lemma binomial_remainder_bound (s x : ℂ) (N : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hs : ‖s‖ ≤ M) (hx : M * ‖x‖ ≤ 1 / 2) :
    ‖(1 + x) ^ (-s) - ∑ k ∈ range N, Ring.choose (-s) k * x ^ k‖ ≤
      2 * (M * ‖x‖) ^ N := by
  have hx' : ‖x‖ < 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (norm_nonneg x)]
  have hsum : HasSum (fun k : ℕ => Ring.choose (-s) k * x ^ k) ((1 + x) ^ (-s)) := by
    have hb : x ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa using hx'
    simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
      (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hb
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  let r := M * ‖x‖
  have hr : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith
  have hbound (j : ℕ) : ‖Ring.choose (-s) (j + N) * x ^ (j + N)‖ ≤ r ^ (j + N) := by
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_choose_le hM hs _) (by positivity)
  have hg : Summable (fun j : ℕ => r ^ (j + N)) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hr hr1)
  calc
    _ ≤ ∑' j : ℕ, r ^ (j + N) := by
      exact (norm_tsum_le_tsum_norm (hg.of_nonneg_of_le (fun _ => norm_nonneg _) hbound))
        |>.trans (Summable.tsum_le_tsum hbound
          (hg.of_nonneg_of_le (fun _ => norm_nonneg _) hbound) hg)
    _ = r ^ N * (1 - r)⁻¹ := by
      simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr hr1]
      exact mul_comm _ _
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr1)]
      linarith


private noncomputable def taylorTerm (D E : ℂ → ℂ) (u : ℕ → ℂ) (k j : ℕ) (s : ℂ) : ℂ :=
  D s * E s ^ j * (Ring.choose (-s) k * u j ^ k)

private noncomputable def remainder (G : ℕ → ℂ) (D E : ℂ → ℂ) (u : ℕ → ℂ)
    (N j : ℕ) (s : ℂ) : ℂ :=
  G j ^ (-s) - ∑ k ∈ range N, taylorTerm D E u k j s

private lemma differentiable_remainder {G : ℕ → ℂ} (hG : ∀ j, G j ≠ 0)
    {D E : ℂ → ℂ} (hD : Differentiable ℂ D) (hE : Differentiable ℂ E)
    (u : ℕ → ℂ) (N j : ℕ) : Differentiable ℂ (remainder G D E u N j) := by
  apply (differentiable_id.neg.const_cpow (.inl (hG j))).sub
  apply Differentiable.fun_sum
  intro k _
  exact (hD.mul (hE.pow j)).mul ((differentiable_choose k).mul_const _)

private lemma remainder_converges {G : ℕ → ℂ} (hG : ∀ j, G j ≠ 0)
    {D E : ℂ → ℂ} (hD : Differentiable ℂ D) (hE : Differentiable ℂ E)
    {u : ℕ → ℂ} {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hq' : q < 1)
    (hu : ∀ j, ‖u j‖ ≤ C * q ^ j)
    (hfac : ∀ j s, G j ^ (-s) = D s * E s ^ j * (1 + u j) ^ (-s))
    (N : ℕ) (s : ℂ) (hs : ‖E s‖ * q ^ N < 1) :
    Summable (fun j => remainder G D E u N j s) ∧
      DifferentiableAt ℂ (fun z => ∑' j, remainder G D E u N j z) s := by
  obtain ⟨r, hr, hr'⟩ := exists_between hs
  let M := ‖s‖ + 1
  let K := ‖D s‖ + 1
  -- Bound the Taylor remainder uniformly in a neighborhood of the given point.
  let V : Set ℂ := {z | ‖z‖ < M ∧ ‖D z‖ < K ∧ ‖E z‖ * q ^ N < r}
  have hV : IsOpen V :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt hD.continuous.norm continuous_const).inter
        (isOpen_lt (hE.continuous.norm.mul continuous_const) continuous_const))
  have hVs : s ∈ V := ⟨by dsimp [M]; linarith, by dsimp [K]; linarith, hr⟩
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg s]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr0 : 0 ≤ r := le_trans (by positivity : 0 ≤ ‖E s‖ * q ^ N) hr.le
  have hsmall : ∀ᶠ j : ℕ in atTop, M * (C * q ^ j) < 1 / 2 := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C).const_mul M
    apply (tendsto_order.mp ht).2 _ (by simp)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hsmall
  let A := K * (2 * (M * C) ^ N)
  have hb (j : ℕ) (z : ℂ) (hz : z ∈ V) :
      ‖remainder G D E u N (j + J) z‖ ≤ A * r ^ (j + J) := by
    have hz' : ‖z‖ < M ∧ ‖D z‖ < K ∧ ‖E z‖ * q ^ N < r := hz
    have hMl : 0 ≤ M := by linarith
    have hx := (mul_le_mul_of_nonneg_left (hu (j + J)) hMl).trans
      (hJ _ (by omega)).le
    rw [remainder, hfac]
    simp only [taylorTerm]
    rw [← mul_sum, ← mul_sub, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ K * ‖E z‖ ^ (j + J) * (2 * (M * ‖u (j + J)‖) ^ N) := by
        gcongr
        · exact hz'.2.1.le
        · exact binomial_remainder_bound z _ N hM hz'.1.le hx
      _ ≤ K * ‖E z‖ ^ (j + J) * (2 * (M * (C * q ^ (j + J))) ^ N) := by
        gcongr
        exact hu _
      _ = A * (‖E z‖ * q ^ N) ^ (j + J) := by
        dsimp [A]
        simp only [mul_pow, ← pow_mul]
        rw [Nat.mul_comm N (j + J)]
        ring
      _ ≤ _ := by
        gcongr
        exact hz'.2.2.le
  have hmajor : Summable (fun j : ℕ => A * r ^ (j + J)) :=
    ((summable_nat_add_iff J).mpr (summable_geometric_of_lt_one hr0 hr')).mul_left A
  have hsummable (z : ℂ) (hz : z ∈ V) : Summable (fun j => remainder G D E u N j z) :=
    (summable_nat_add_iff J).mp (hmajor.of_norm_bounded fun j => hb j z hz)
  have htail : DifferentiableAt ℂ (fun z => ∑' j, remainder G D E u N (j + J) z) s :=
    (Complex.differentiableOn_tsum_of_summable_norm hmajor
      (fun j => (differentiable_remainder hG hD hE u N (j + J)).differentiableOn)
      hV hb).differentiableAt (hV.mem_nhds hVs)
  refine ⟨hsummable s hVs, ?_⟩
  have hprefix : Differentiable ℂ (fun z => ∑ j ∈ range J, remainder G D E u N j z) :=
    Differentiable.fun_sum fun j _ => differentiable_remainder hG hD hE u N j
  apply ((hprefix s).add htail).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hVs] with z hz
  exact ((hsummable z hz).sum_add_tsum_nat_add J).symm


private noncomputable def exponentialRatio (L A s : ℂ) : ℂ := exp (A - L * s)

private noncomputable def correction {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i, a i * exp (b i) ^ j

private noncomputable def wordAmplitude {ι : Type*} (D : ℂ → ℂ) (a : ι → ℂ)
    {k : ℕ} (w : Fin k → ι) (s : ℂ) : ℂ :=
  D s * Ring.choose (-s) k * ∏ i, a (w i)

private noncomputable def wordRate {ι : Type*} (b : ι → ℂ) {k : ℕ} (w : Fin k → ι) : ℂ :=
  ∑ i, b (w i)

private noncomputable def polarLayer {ι : Type*} [Fintype ι] (D : ℂ → ℂ) (L : ℂ)
    (a b : ι → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ w : Fin k → ι, wordAmplitude D a w s / (1 - exponentialRatio L (wordRate b w) s)

private lemma ratio_norm_le {ι : Type*} {b : ι → ℂ} {q : ℝ}
    (hb : ∀ i, ‖exp (b i)‖ ≤ q) {k : ℕ} (w : Fin k → ι) (L s : ℂ) :
    ‖exponentialRatio L (wordRate b w) s‖ ≤ ‖exponentialRatio L 0 s‖ * q ^ k := by
  simp only [exponentialRatio, wordRate, sub_eq_add_neg, exp_add, exp_sum,
    zero_add, norm_mul, norm_prod]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin k, q := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb (w i))
    _ = _ := by simp

private lemma taylorTerm_sum {ι : Type*} [Fintype ι] (D : ℂ → ℂ) (L : ℂ)
    (a b : ι → ℂ) (k j : ℕ) (s : ℂ) :
    taylorTerm D (exponentialRatio L 0) (correction a b) k j s =
      ∑ w : Fin k → ι, wordAmplitude D a w s * exponentialRatio L (wordRate b w) s ^ j := by
  simp only [taylorTerm, correction, Fintype.sum_pow, mul_sum, wordAmplitude,
    exponentialRatio, wordRate, sub_eq_add_neg, exp_add, exp_sum, zero_add, mul_pow,
    prod_mul_distrib, Finset.prod_pow]
  apply sum_congr rfl
  intro w _
  ring

private lemma layer_hasSum {ι : Type*} [Fintype ι] (D : ℂ → ℂ) (L : ℂ)
    {a b : ι → ℂ} {q : ℝ} (hb : ∀ i, ‖exp (b i)‖ ≤ q)
    (k : ℕ) (s : ℂ) (hs : ‖exponentialRatio L 0 s‖ * q ^ k < 1) :
    HasSum (fun j => taylorTerm D (exponentialRatio L 0) (correction a b) k j s)
      (polarLayer D L a b k s) := by
  unfold polarLayer
  simp_rw [taylorTerm_sum, div_eq_mul_inv]
  apply hasSum_sum
  intro w _
  exact (hasSum_geometric_of_norm_lt_one ((ratio_norm_le hb w L s).trans_lt hs)).mul_left _

private lemma differentiable_exponentialRatio (L A : ℂ) :
    Differentiable ℂ (exponentialRatio L A) := by
  unfold exponentialRatio
  fun_prop

private lemma scaled_inverse_limit {L : ℂ} (hL : L ≠ 0) (A s₀ : ℂ) :
    ∃ r : ℂ, Tendsto (fun s => (s - s₀) * (1 - exponentialRatio L A s)⁻¹)
      (𝓝[≠] s₀) (𝓝 r) := by
  let g : ℂ → ℂ := fun s => 1 - exponentialRatio L A s
  change ∃ r : ℂ, Tendsto (fun s => (s - s₀) * (g s)⁻¹) (𝓝[≠] s₀) (𝓝 r)
  by_cases h : g s₀ = 0
  · have he : exponentialRatio L A s₀ = 1 := (sub_eq_zero.mp h).symm
    have hd : HasDerivAt g L s₀ := by
      have ha := (hasDerivAt_const s₀ A).sub (hasDerivAt_id s₀ |>.const_mul L)
      have hh := (hasDerivAt_const s₀ (1 : ℂ)).sub ha.cexp
      change exp (A - L * s₀) = 1 at he
      simpa [g, exponentialRatio, he, Pi.sub_def] using hh
    refine ⟨L⁻¹, (hd.tendsto_slope.inv₀ hL).congr' ?_⟩
    exact Eventually.of_forall fun s => by
      simp [slope_def_field, h, div_eq_mul_inv, mul_comm]
  · have hg : ContinuousAt g s₀ :=
      (continuousAt_const.sub ((differentiable_exponentialRatio L A s₀).continuousAt))
    refine ⟨0, ?_⟩
    have hh : Tendsto (fun s : ℂ => s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℂ => s - s₀) s₀ := by fun_prop
      simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hh.mul ((hg.tendsto.inv₀ h).mono_left nhdsWithin_le_nhds)

private lemma word_limit {ι : Type*} {L : ℂ} (hL : L ≠ 0)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D) (a b : ι → ℂ)
    {k : ℕ} (w : Fin k → ι) (s₀ : ℂ) :
    ∃ r : ℂ, Tendsto
      (fun s => (s - s₀) * (wordAmplitude D a w s / (1 - exponentialRatio L (wordRate b w) s)))
      (𝓝[≠] s₀) (𝓝 r) := by
  obtain ⟨r, hr⟩ := scaled_inverse_limit hL (wordRate b w) s₀
  have hd : Differentiable ℂ (wordAmplitude D a w) :=
    (hD.mul (differentiable_choose k)).mul_const _
  refine ⟨wordAmplitude D a w s₀ * r, ?_⟩
  have ht := ((hd s₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hr
  exact ht.congr fun s => by simp only [div_eq_mul_inv]; ring


private lemma scaled_sum_limit {ι : Type*} (t : Finset ι) (g : ι → ℂ → ℂ) (s₀ : ℂ)
    (h : ∀ i ∈ t, ∃ r : ℂ, Tendsto (fun s => (s - s₀) * g i s) (𝓝[≠] s₀) (𝓝 r)) :
    ∃ r : ℂ, Tendsto (fun s => (s - s₀) * ∑ i ∈ t, g i s) (𝓝[≠] s₀) (𝓝 r) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    obtain ⟨x, hx⟩ := h i (mem_insert_self _ _)
    obtain ⟨y, hy⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨x + y, by simpa only [sum_insert hi, mul_add] using hx.add hy⟩

private lemma continuation_of_root_expansion {ι : Type*} [Fintype ι]
    {G : ℕ → ℂ} (hG : ∀ j, G j ≠ 0) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {L : ℂ} (hL : L ≠ 0) (a b : ι → ℂ) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hb : ∀ i, ‖exp (b i)‖ ≤ q)
    (hfac : ∀ j s, G j ^ (-s) =
      D s * exponentialRatio L 0 s ^ j * (1 + correction a b j) ^ (-s))
    (hE : ∀ s : ℂ, 0 < s.re → ‖exponentialRatio L 0 s‖ < 1) (S : Set ℂ)
    (hp : ∀ (k : ℕ) (w : Fin k → ι) (s : ℂ),
      exponentialRatio L (wordRate b w) s = 1 → s ∈ S) :
    ∃ f : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re → f s = ∑' j, G j ^ (-s)) ∧
      (∀ s : ℂ, s ∉ S → DifferentiableAt ℂ f s) ∧
      ∀ s₀ : ℂ, s₀ ∈ S → ∃ r : ℂ, Tendsto (fun s => (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 r) := by
  classical
  -- Subtract the first N Taylor terms and add back their geometric continuations.
  let E := exponentialRatio L 0
  let U (N : ℕ) : Set ℂ := {s | ‖E s‖ * q ^ N < 1}
  let R (N : ℕ) := remainder G D E (correction a b) N
  let P := polarLayer D L a b
  let fN (N : ℕ) (s : ℂ) := (∑' j, R N j s) + ∑ k ∈ range N, P k s
  have hEd := differentiable_exponentialRatio L 0
  have hUopen (N : ℕ) : IsOpen (U N) :=
    isOpen_lt (hEd.continuous.norm.mul continuous_const) continuous_const
  have hUmono (n m : ℕ) (hnm : n ≤ m) : U n ⊆ U m := by
    intro s hs
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.le hq'.le hnm) (norm_nonneg (E s))).trans_lt hs
  have hcover (s : ℂ) : ∃ N, s ∈ U N := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul ‖E s‖
    have hev := (tendsto_order.mp ht).2 1 (by simp)
    exact (eventually_atTop.mp hev).imp fun n hn => hn n le_rfl
  have hu (j : ℕ) : ‖correction a b j‖ ≤ (∑ i, ‖a i‖) * q ^ j := by
    rw [correction, sum_mul]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i) _) (norm_nonneg _)
  have hR (N : ℕ) (s : ℂ) (hs : s ∈ U N) :
      Summable (fun j => R N j s) ∧ DifferentiableAt ℂ (fun z => ∑' j, R N j z) s :=
    remainder_converges hG hD hEd (sum_nonneg fun _ _ => norm_nonneg _) hq hq' hu hfac N s hs
  have hstep (N : ℕ) (s : ℂ) (hs : s ∈ U N) : fN (N + 1) s = fN N s := by
    have hT := layer_hasSum D L (a := a) hb N s hs
    have hsum := (hR N s hs).1.hasSum.sub hT
    have he (j : ℕ) : R N j s - taylorTerm D E (correction a b) N j s = R (N + 1) j s := by
      simp only [R, remainder, sum_range_succ]
      ring
    have ht : HasSum (fun j => R (N + 1) j s) ((∑' j, R N j s) - P N s) := by
      have hf' : (fun j => R N j s - taylorTerm D E (correction a b) N j s) =
          fun j => R (N + 1) j s := funext he
      rw [← hf']
      exact hsum
    simp only [fN, ht.tsum_eq, sum_range_succ]
    ring
  have hagree (n m : ℕ) (hnm : n ≤ m) (s : ℂ) (hs : s ∈ U n) : fN m s = fN n s := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hstep m s (hUmono n m hm hs)).trans ih
  -- Agreement on overlaps makes the choice of cutoff immaterial locally.
  let f (s : ℂ) := fN (Nat.find (hcover s)) s
  have hf (n : ℕ) (s : ℂ) (hs : s ∈ U n) : f s = fN n s :=
    (hagree _ _ (Nat.find_min' (hcover s) hs) s (Nat.find_spec (hcover s))).symm
  have hlocal (n : ℕ) (s : ℂ) (hs : s ∈ U n) : f =ᶠ[𝓝 s] fN n := by
    filter_upwards [(hUopen n).mem_nhds hs] with z hz
    exact hf n z hz
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s ∈ U 0 := by simpa [U, E] using hE s hs
    rw [hf 0 s hs']
    simp [fN, R, remainder]
  · intro s hs
    obtain ⟨n, hn⟩ := hcover s
    apply ((hR n s hn).2.add ?_).congr_of_eventuallyEq (hlocal n s hn)
    apply DifferentiableAt.fun_sum
    intro k _
    apply DifferentiableAt.fun_sum
    intro w _
    have hnum : Differentiable ℂ (wordAmplitude D a w) :=
      (hD.mul (differentiable_choose k)).mul_const _
    have hden : DifferentiableAt ℂ (fun z => 1 - exponentialRatio L (wordRate b w) z) s := by
      unfold exponentialRatio
      fun_prop
    exact (hnum s).div hden (sub_ne_zero.mpr fun hh => hs (hp k w s hh.symm))
  · intro s₀ _
    obtain ⟨n, hn⟩ := hcover s₀
    have hRlim : Tendsto (fun s => (s - s₀) * ∑' j, R n j s) (𝓝[≠] s₀) (𝓝 0) := by
      have hsub : ContinuousAt (fun s : ℂ => s - s₀) s₀ := by fun_prop
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa only [sub_self, zero_mul] using
        hsub.tendsto.mul (hR n s₀ hn).2.continuousAt.tendsto
    obtain ⟨r, hr⟩ := scaled_sum_limit (range n) P s₀ fun k _ =>
      scaled_sum_limit univ _ s₀ fun w _ => word_limit hL hD a b w s₀
    refine ⟨r, ?_⟩
    have ht : Tendsto (fun s => (s - s₀) * fN n s) (𝓝[≠] s₀) (𝓝 r) := by
      simpa only [fN, mul_add, zero_add] using hRlim.add hr
    apply ht.congr'
    filter_upwards [(hlocal n s₀ hn).filter_mono nhdsWithin_le_nhds] with s hs
    rw [hs]

end Helpers

/-- **Meromorphic continuation of the ℓ-generalized Fibonacci zeta function.** Let $\ell \ge 2$,
let $F$ be an $\ell$-generalized Fibonacci sequence, let $\alpha > 1$ be a real number with
$\alpha^\ell = \sum_{i=0}^{\ell-1} \alpha^i$, and let $S$ be the set of possible poles determined
by $\ell$ and $\alpha$. Then there is a function $f : \mathbb{C} \to \mathbb{C}$ such that
$f(s) = \sum_{n \ge 1} F(n)^{-s}$ for every complex $s$ with $\operatorname{Re} s > 0$, $f$ is
complex differentiable at every point outside $S$, and for every $s_0 \in S$ the limit of
$(s - s_0) f(s)$ as $s \to s_0$ with $s \ne s_0$ exists in $\mathbb{C}$.

The last clause says that $f$ has at most simple poles, all lying in $S$; the residues are
stated separately.

Source: Nabin Kumar Meher and Dilip Kumar Sahoo, *Analytic Continuation of the
ℓ-Generalized Fibonacci Zeta Function*, INTEGERS 24 (2024), Article A85, Theorem 1. -/
public theorem lGeneralizedFibonacciZeta_meromorphicContinuation
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (F : ℤ → ℤ)
    (hF : IsLGeneralizedFibonacci ℓ F) (α : ℝ) (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) :
    ∃ f : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re →
        f s = ∑' j : ℕ, ((F ((j : ℤ) + 1) : ℂ) ^ (-s))) ∧
      (∀ s : ℂ, s ∉ lGeneralizedFibonacciZetaPoleSet ℓ α →
        DifferentiableAt ℂ f s) ∧
      ∀ s₀ : ℂ, s₀ ∈ lGeneralizedFibonacciZetaPoleSet ℓ α →
        ∃ r : ℂ,
          Tendsto (fun s : ℂ => (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 r)
    := by
  classical
  obtain ⟨d, c, hd, hFexp⟩ := recurrence_dominant hℓ hF hα hαroot
  let B := lGeneralizedFibonacciOtherRoots ℓ α
  let G : ℕ → ℂ := fun j => F ((j : ℤ) + 1)
  let L := Complex.log (α : ℂ)
  let a : B → ℂ := fun β => c β / (d : ℂ)
  let b : B → ℂ := fun β => Complex.log β - L
  let D : ℂ → ℂ := fun s => (d : ℂ) ^ (-s)
  have hαpos : 0 < α := by positivity
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαpos.ne'
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hLreal : L = (Real.log α : ℂ) := (Complex.ofReal_log hαpos.le).symm
  have hLpos : 0 < Real.log α := Real.log_pos hα
  have hL : L ≠ 0 := hLreal ▸ Complex.ofReal_ne_zero.mpr hLpos.ne'
  have hG (j : ℕ) : G j ≠ 0 := Int.cast_ne_zero.mpr (recurrence_pos hℓ hF j).ne'
  have hD : Differentiable ℂ D := differentiable_id.neg.const_cpow (.inl hd0)
  have haRoot : (α : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (α : ℂ) ^ i := by
    exact_mod_cast hαroot
  have hroot (β : B) : (β : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (β : ℂ) ^ i :=
    mem_characteristic_roots.mp (Multiset.mem_toFinset.mp (mem_of_mem_erase β.property))
  have hbexp (β : B) : Complex.exp (b β) = (β : ℂ) / (α : ℂ) := by
    dsimp only [b, L]
    rw [Complex.exp_sub, Complex.exp_log (root_ne_zero (by omega) (hroot β)),
      Complex.exp_log hα0]
  have hbnorm (β : B) : ‖Complex.exp (b β)‖ < 1 := by
    have h := other_root_norm_lt (by omega) hα haRoot (hroot β)
      (ne_of_mem_erase β.property)
    rw [hbexp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hαpos,
      div_lt_one hαpos]
    exact h
  have hqexists : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ β, ‖Complex.exp (b β)‖ ≤ q := by
    by_cases h : (univ : Finset B).Nonempty
    · obtain ⟨β, _, hβ⟩ := exists_max_image univ (fun β : B => ‖Complex.exp (b β)‖) h
      refine ⟨(‖Complex.exp (b β)‖ + 1) / 2, by linarith [norm_nonneg (Complex.exp (b β))],
        by linarith [hbnorm β], fun γ => (hβ γ (mem_univ γ)).trans ?_⟩
      linarith [hbnorm β]
    · exact ⟨1 / 2, by norm_num, by norm_num, fun β => (h ⟨β, mem_univ β⟩).elim⟩
  obtain ⟨q, hq, hq', hbq⟩ := hqexists
  have hfac (j : ℕ) (s : ℂ) : G j ^ (-s) =
      D s * exponentialRatio L 0 s ^ j * (1 + correction a b j) ^ (-s) := by
    have hprod : G j = ((d * α ^ j : ℝ) : ℂ) * (1 + correction a b j) := by
      have hc : correction a b j =
          ∑ β ∈ B, (c β / (d : ℂ)) * (β / (α : ℂ)) ^ j := by
        simp only [correction, a, hbexp]
        rw [univ_eq_attach]
        exact sum_attach B (fun β => (c β / (d : ℂ)) * (β / (α : ℂ)) ^ j)
      rw [hc, Complex.ofReal_mul, Complex.ofReal_pow, mul_add, mul_one, mul_sum]
      refine (hFexp j).trans (congrArg ((d : ℂ) * (α : ℂ) ^ j + ·) ?_)
      apply sum_congr rfl
      intro β _
      rw [div_pow]
      field_simp [hd0, hα0]
    have harg : ((d * α ^ j : ℝ) : ℂ).arg = 0 :=
      Complex.arg_ofReal_of_nonneg (by positivity)
    have hαarg : (α : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hαpos.le
    have hαpow : ((α : ℂ) ^ j) ^ (-s) = exponentialRatio L 0 s ^ j := by
      rw [← Complex.cpow_nat_mul' (n := j) (by simp [hαarg, Real.pi_pos])
        (by simp [hαarg, Real.pi_nonneg]), Complex.cpow_nat_mul,
        Complex.cpow_def_of_ne_zero hα0, exponentialRatio, zero_sub, mul_neg]
    rw [hprod, Complex.mul_cpow (by
      simpa only [harg, zero_add] using
        ⟨Complex.neg_pi_lt_arg (1 + correction a b j),
          Complex.arg_le_pi (1 + correction a b j)⟩) (-s),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hd.le (by positivity),
      Complex.ofReal_pow, hαpow]
  have hE (s : ℂ) (hs : 0 < s.re) : ‖exponentialRatio L 0 s‖ < 1 := by
    rw [exponentialRatio, zero_sub, Complex.norm_exp, Complex.neg_re, hLreal]
    simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hLpos hs))
  refine continuation_of_root_expansion hG hD hL a b hq hq' hbq hfac hE _ ?_
  intro k w s hs
  -- Group the ordered choices of roots by their multiplicities.
  let κ (β : ℂ) : ℕ := (univ.filter fun i : Fin k => (w i : ℂ) = β).card
  have hmaps (i : Fin k) (_ : i ∈ univ) : (w i : ℂ) ∈ B := (w i).property
  have hk : ∑ β ∈ B, κ β = k := by
    have hh := sum_fiberwise_of_maps_to' hmaps (fun _ : ℂ => (1 : ℕ))
    simpa [κ] using hh
  have hlogs : (∑ β ∈ B, (κ β : ℂ) * Complex.log β) =
      ∑ i : Fin k, Complex.log (w i : ℂ) := by
    have hh := sum_fiberwise_of_maps_to' hmaps Complex.log
    simpa [κ, nsmul_eq_mul] using hh
  have hrate : wordRate b w = (∑ β ∈ B, (κ β : ℂ) * Complex.log β) - (k : ℂ) * L := by
    simp [wordRate, b, sum_sub_distrib, hlogs, nsmul_eq_mul]
  rw [exponentialRatio, ← Complex.exp_zero] at hs
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hs
  refine ⟨κ, -m, ?_⟩
  change s = -((∑ β ∈ B, κ β : ℕ) : ℂ) +
    (2 * ((-m : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I +
      ∑ β ∈ B, (κ β : ℂ) * Complex.log β) / L
  rw [hk, Int.cast_neg]
  rw [hrate] at hm
  apply (mul_right_cancel₀ hL)
  field_simp [hL]
  linear_combination -hm

end

end MetaMathlibExt
