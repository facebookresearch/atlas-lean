/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.InclusionBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Concentration on subsets of a fixed size

A product expansion with nonnegative increments bounds the exponential moment of a fixed-size
sample. The argument uses finite sums and the quadratic remainder of the exponential at zero.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- If the weights of `U` are in `[0,b]`, `0 ≤ l`, and `l b ≤ 1`, the exponential moment at `l`
of the sum in a uniform `m`-subset is at most `exp (l μ + m (l b)²)`, where `μ` is the sample
mean total. We assume `U` nonempty and `m ≤ U.card` and multiply by the number of samples. -/
public theorem sample_exp_sum_le {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ}
    (hU : U.Nonempty) (hm : m ≤ U.card) {b l : ℝ} (hw : ∀ v ∈ U, 0 ≤ w v ∧ w v ≤ b)
    (hl : 0 ≤ l) (hlb : l * b ≤ 1) :
    (∑ S ∈ U.powersetCard m, Real.exp (l * ∑ i ∈ S, w i)) ≤ (U.powersetCard m).card *
      Real.exp (l * ((m : ℝ) / U.card * ∑ i ∈ U, w i) + m * (l * b) ^ 2) := by
  let a i := Real.exp (l * w i) - 1
  let p := (m : ℝ) / U.card
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have ha (i : V) (hi : i ∈ U) : 0 ≤ a i := sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (mul_nonneg hl (hw i hi).1))
  have hpoint (i : V) (hi : i ∈ U) : 1 + p * a i ≤ Real.exp (p * (l * w i + (l * b) ^ 2)) := by
    have hx := mul_nonneg hl (hw i hi).1
    have hxb := mul_le_mul_of_nonneg_left (hw i hi).2 hl
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (by rw [abs_of_nonneg hx]; exact hxb.trans hlb))).2
    have ha' : a i ≤ l * w i + (l * b) ^ 2 := by
      dsimp only [a]
      linarith only [he, pow_le_pow_left₀ hx hxb 2]
    linarith only [mul_le_mul_of_nonneg_left ha' hp, Real.add_one_le_exp (p * (l * w i + (l*b)^2))]
  calc
    _ = ∑ S ∈ U.powersetCard m, ∏ i ∈ S, (1 + a i) := by
      apply sum_congr rfl
      intro S _
      rw [mul_sum, Real.exp_sum]
      apply prod_congr rfl
      intro i _
      dsimp only [a]
      ring
    _ ≤ (U.powersetCard m).card * ∏ i ∈ U, (1 + p * a i) := sum_sample_product_le U hU hm a ha
    _ ≤ (U.powersetCard m).card * ∏ i ∈ U, Real.exp (p * (l * w i + (l * b) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact prod_le_prod₀ (fun i hi => add_nonneg zero_le_one (mul_nonneg hp (ha i hi))) hpoint
    _ = _ := by
      rw [← Real.exp_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      have hn : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hU)).ne'
      congr 2
      dsimp only [p]
      field_simp

/-- For weights in `[0,b]` on a nonempty finite population, with `b > 0` and positive sample
size `m ≤ U.card`, the fraction of `m`-subsets exceeding the expected total by at least `t ≥ 0`
is at most `exp (-t² / (4 m b²))`. The bound is written in counts. -/
public theorem sample_upper_tail {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ U.card) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hw : ∀ v ∈ U, 0 ≤ w v ∧ w v ≤ b) :
    let μ := (m : ℝ) / U.card * ∑ i ∈ U, w i
    (((U.powersetCard m).filter fun S => μ + t ≤ ∑ i ∈ S, w i).card : ℝ) ≤
      (U.powersetCard m).card * Real.exp (-t ^ 2 / (4 * m * b ^ 2)) := by
  let μ := (m : ℝ) / U.card * ∑ i ∈ U, w i
  let Ω := U.powersetCard m
  let H := Ω.filter fun S => μ + t ≤ ∑ i ∈ S, w i
  change (H.card : ℝ) ≤ Ω.card * _
  have hmean : 0 ≤ μ := mul_nonneg (by positivity) (sum_nonneg fun i hi => (hw i hi).1)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases htb : t ≤ m * b
  · let l := t / (2 * m * b ^ 2)
    have hl : 0 ≤ l := div_nonneg ht (by positivity)
    have hlb : l * b ≤ 1 := by
      dsimp only [l]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right htb hb.le, mul_nonneg hm'.le (sq_nonneg b)]
    have hmgf := sample_exp_sum_le U w (card_pos.mp (hm.trans_le hmn)) hmn hw hl hlb
    have hsum : H.card * Real.exp (l * (μ + t)) ≤ Ω.card * Real.exp (l * μ + m * (l * b) ^ 2) := by
      calc
        _ = ∑ _S ∈ H, Real.exp (l * (μ + t)) := by simp
        _ ≤ ∑ S ∈ H, Real.exp (l * ∑ i ∈ S, w i) := sum_le_sum fun S hS =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hS).2 hl)
        _ ≤ ∑ S ∈ Ω, Real.exp (l * ∑ i ∈ S, w i) := sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
        _ ≤ _ := hmgf
    apply le_of_mul_le_mul_right (a := Real.exp (l * (μ + t))) _ (Real.exp_pos _)
    apply hsum.trans_eq
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [l]
    field_simp
    ring
  · have hempty : H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hs, htS⟩ := mem_filter.mp hS
      obtain ⟨hSU, hSm⟩ := mem_powersetCard.mp hs
      have hmax := sum_le_card_nsmul S w b (fun v hv => (hw v (hSU hv)).2)
      rw [hSm, nsmul_eq_mul] at hmax
      linarith only [htS, hmax, hmean, lt_of_not_ge htb]
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

end MathlibExt.GraphTheory.RamseyInducedSizes
