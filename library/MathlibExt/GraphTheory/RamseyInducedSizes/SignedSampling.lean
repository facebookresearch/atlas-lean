/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SamplingTail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two-sided concentration for signed weights

Shifting the weights allows a nonnegative-product bound to apply to either tail. Passing to
the complementary sample replaces the number drawn by the smaller of the two sample sizes.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem signed_upper {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ U.card) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hw : ∀ v ∈ U, |w v| ≤ b) :
    let μ := (m : ℝ) / U.card * ∑ v ∈ U, w v
    (((U.powersetCard m).filter fun x => t ≤ (∑ v ∈ x, w v) - μ).card : ℝ) ≤
      (U.powersetCard m).card * Real.exp (-t ^ 2 / (16 * m * b ^ 2)) := by
  let a v := w v + b
  have ha (v : V) (hv : v ∈ U) : 0 ≤ a v ∧ a v ≤ 2 * b := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hw v hv)
    dsimp only [a]
    constructor <;> linarith
  have hn : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm.trans_le hmn)).ne'
  have hmean : (m : ℝ) / U.card * ∑ v ∈ U, a v = (m : ℝ) / U.card * ∑ v ∈ U, w v + m * b := by
    dsimp only [a]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add]
    field_simp
  have he := filter_congr (s := U.powersetCard m) (p := fun x =>
    (m : ℝ) / U.card * (∑ i ∈ U, a i) + t ≤ ∑ i ∈ x, a i) (q := fun x =>
    t ≤ (∑ i ∈ x, w i) - (m : ℝ) / U.card * ∑ i ∈ U, w i) (fun x hx => by
      rw [hmean]
      dsimp only [a]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hx).2]
      constructor <;> intro h <;> linarith only [h])
  have h := sample_upper_tail U a hm hmn (show 0 < 2*b by positivity) ht ha
  dsimp only at h ⊢
  rw [he, show 4 * (m : ℝ) * (2*b)^2 = 16 * m * b^2 by ring] at h
  exact h

private theorem signed_two {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ U.card) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hw : ∀ v ∈ U, |w v| ≤ b) :
    let μ := (m : ℝ) / U.card * ∑ v ∈ U, w v
    (((U.powersetCard m).filter fun x => t ≤ |(∑ v ∈ x, w v) - μ|).card : ℝ) ≤
      2 * (U.powersetCard m).card * Real.exp (-t ^ 2 / (16 * m * b ^ 2)) := by
  classical
  let S := U.powersetCard m
  let μ := (m : ℝ) / U.card * ∑ v ∈ U, w v
  let D (x : Finset V) := (∑ v ∈ x, w v) - μ
  have h1 := signed_upper U w hm hmn hb ht hw
  have h2 := signed_upper U (fun v => -w v) hm hmn hb ht (fun v hv => by simpa using hw v hv)
  dsimp only at h2
  simp only [sum_neg_distrib, mul_neg, sub_neg_eq_add] at h2
  have hunion : S.filter (fun x => t ≤ |D x|) ⊆ S.filter (fun x => t ≤ D x) ∪
      S.filter (fun x => t ≤ μ - ∑ v ∈ x, w v) := by
    intro x hx
    obtain ⟨hxS, hv⟩ := mem_filter.mp hx
    by_cases h : 0 ≤ D x
    · rw [abs_of_nonneg h] at hv
      exact mem_union_left _ (mem_filter.mpr ⟨hxS, hv⟩)
    · rw [abs_of_neg (lt_of_not_ge h)] at hv
      exact mem_union_right _ (mem_filter.mpr ⟨hxS, by dsimp only [D] at hv; linarith only [hv]⟩)
  have hur := (card_le_card hunion).trans (card_union_le ..)
  change (((S.filter fun x => t ≤ |D x|).card : ℝ)) ≤ _
  change ((S.filter (fun x => t ≤ D x)).card : ℝ) ≤ _ at h1
  simp only [add_comm (-(∑ v ∈ _, w v)) _, ← sub_eq_add_neg] at h2
  have hur' := (Nat.cast_le (α := ℝ)).mpr hur
  push_cast at hur'
  linarith only [hur', h1, h2]

/-- For a uniform `m`-subset of `U`, with `0 < m < U.card` and `|w| ≤ b`, `b > 0`, the fraction
with absolute deviation from its mean at least `t ≥ 0` is at most
`2 exp (-t² / (16 min(m, U.card-m) b²))`. Both sides are multiplied by the number of samples. -/
public theorem sample_abs_tail {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ} (hm : 0 < m)
    (hmn : m < U.card) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hw : ∀ v ∈ U, |w v| ≤ b) :
    let μ := (m : ℝ) / U.card * ∑ v ∈ U, w v
    (((U.powersetCard m).filter fun x => t ≤ |(∑ v ∈ x, w v) - μ|).card : ℝ) ≤
      2 * (U.powersetCard m).card * Real.exp (-t ^ 2 / (16 * (min m (U.card-m) : ℕ) * b ^ 2)) := by
  classical
  by_cases hmin : m ≤ U.card - m
  · simpa only [min_eq_left hmin] using signed_two U w hm hmn.le hb ht hw
  let k := U.card - m
  let W := ∑ v ∈ U, w v
  let μ (j : ℕ) := (j : ℝ) / U.card * W
  let bad (j : ℕ) := (U.powersetCard j).filter fun x => t ≤ |(∑ v ∈ x, w v) - μ j|
  have hn : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm.trans hmn)).ne'
  have hmu : μ m + μ k = W := by
    dsimp only [μ,k]
    rw [Nat.cast_sub hmn.le]
    field_simp
    ring
  have hcount : (bad m).card ≤ (bad k).card := by
    apply card_le_card_of_injOn (U \ ·)
    · intro x hx
      obtain ⟨hS, hdev⟩ := mem_filter.mp hx
      obtain ⟨hxU, hxm⟩ := mem_powersetCard.mp hS
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset hxU, hxm]
      have hsum : (∑ v ∈ U \ x, w v) + ∑ v ∈ x, w v = W := sum_sdiff hxU
      rw [show (∑ v ∈ U \ x, w v) - μ k = -((∑ v ∈ x, w v) - μ m) by linarith only [hsum, hmu],
        abs_neg]
      exact hdev
    · intro x hx y hy he
      have hxU := (mem_powersetCard.mp (mem_filter.mp hx).1).1
      have hyU := (mem_powersetCard.mp (mem_filter.mp hy).1).1
      simpa only [Finset.sdiff_sdiff_eq_self hxU, Finset.sdiff_sdiff_eq_self hyU] using
        congrArg (U \ ·) he
  have h := signed_two U w (Nat.sub_pos_of_lt hmn) (Nat.sub_le U.card m) hb ht hw
  dsimp only at h ⊢
  rw [min_eq_right (le_of_not_ge hmin), card_powersetCard, ← Nat.choose_symm hmn.le]
  rw [card_powersetCard] at h
  exact (Nat.cast_le.mpr hcount).trans h

end MathlibExt.GraphTheory.RamseyInducedSizes
