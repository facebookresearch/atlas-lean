/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Restriction
public import MathlibExt.MeasureTheory.ScottishBook163.Stabilization

/-!
# Compressing a marked set to a finite interval of ranks

Suppose a mark at a finite stage has at least a quarter of its indices in `(m,n]`. For every
prefix through `m`, another mark at the same stage covers the corresponding prefix pullback,
has carrier of rank at most `n` and indices at most `n`, and weighs at most twice as much.

## References

* [M. Talagrand, *Maharam's problem*
  (§3, (3.6); §5, Lemma 5.2; §6, Lemma 6.3)][talagrand2006maharam]
-/

@[expose] public section

open Finset
open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- The cost multiplier for retaining at least a quarter of the marks is at most two. -/
theorem restriction_ratio_le_two {s r : ℕ} (hr : 0 < r) (hs : s ≤ 4 * r) (k : ℕ) :
    ((s : ℝ≥0) / r) ^ exponent k ≤ 2 := by
  have hratio : (s : ℝ≥0) / r ≤ 4 := (div_le_iff₀ (by exact_mod_cast hr)).mpr (by exact_mod_cast hs)
  have hE : 0 ≤ exponent k := by unfold exponent; positivity
  have hE' : 2 * exponent k ≤ 1 := by
    unfold exponent
    rw [← div_eq_mul_inv, div_le_one₀ (by positivity)]
    calc (2 : ℝ) ≤ 5 ^ 3 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) _
  calc ((s : ℝ≥0) / r) ^ exponent k ≤ (4 : ℝ≥0) ^ exponent k := NNReal.rpow_le_rpow hratio hE
       _ = (2 : ℝ≥0) ^ ((2 : ℝ) * exponent k) := by rw [NNReal.rpow_mul]; norm_num
       _ ≤ (2 : ℝ≥0) ^ (1 : ℝ) := NNReal.rpow_le_rpow_of_exponent_le (by norm_num) hE'
       _ = _ := NNReal.rpow_one _

/-- Bounded-rank compression at any finite truncation. -/
theorem project_mark {k p : ℕ} {x : Mark Event} (hx : x ∈ stage k p) (m n : ℕ) (z : Point)
    (hkeep : x.indices.card ≤ 4 * (x.indices.filter (fun i ↦ m < i ∧ i ≤ n)).card) :
    ∃ y ∈ stage k p, pinPreimage m z x.carrier ≤ y.carrier ∧ AtRank n y.carrier ∧
      y.indices ⊆ range (n + 1) ∧ y.weight ≤ 2 * x.weight := by
  let J := x.indices.filter (fun i ↦ m < i ∧ i ≤ n)
  have hbd : J ⊆ range (n + 1) := fun _ hi ↦
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2.2)
  have hpos (h : x.indices.Nonempty) : J.Nonempty := by
    apply card_pos.mp
    have hi := card_pos.mpr h
    change x.indices.card ≤ 4 * J.card at hkeep
    omega
  have hwt (r : ℕ) (h : J.Nonempty) :
      x.weight * ((x.indices.card : ℝ≥0) / J.card) ^ exponent r ≤ 2 * x.weight := by
    rw [mul_comm (2 : ℝ≥0)]
    exact mul_le_mul_of_nonneg_left (restriction_ratio_le_two (card_pos.mpr h) hkeep r) zero_le
  by_cases hb : x ∈ baseFamily
  · have hne : x.indices.Nonempty := hb.choose_spec.2.1
    obtain ⟨r, u, _, hsub, hy⟩ := restrict_base_mark hb (filter_subset _ _) (hpos hne)
    refine ⟨_, base_subset_stage k p hy, ?_, ?_, hbd, hwt r (hpos hne)⟩
    · intro a ha
      apply mem_avoid.mpr
      intro i hi
      have hbad := mem_avoid.mp (hsub (show pin m z a ∈ x.carrier from ha)) i hi
      simpa [pin, Nat.not_le.mpr (mem_filter.mp hi).2.1] using hbad
    · intro a b hag
      simp only [mem_avoid]
      exact forall₂_congr fun i hi ↦ by rw [hag i (mem_filter.mp hi).2.2]
  · obtain ⟨r, hkr, hrp, hthin⟩ := exists_layer_of_mem_stage hb k p hx
    have hJ := hpos hthin.1
    have hy := restrict_thin_mark hthin m n z hJ
    let y : Mark Event := ⟨hull n (pinPreimage m z x.carrier), J,
      x.weight * ((x.indices.card : ℝ≥0) / J.card) ^ exponent r⟩
    refine ⟨y, stage_antitone p hkr ?_, ?_, ?_, hbd, hwt r hJ⟩
    · change _ ∈ stage r p
      rw [stage_eq_union]
      exact Or.inr (by simpa only [newMarks, ite_eq_left hrp] using hy)
    · exact fun a ha ↦ mem_hull.mpr ⟨a, ha, fun _ _ ↦ rfl⟩
    · intro a b hag
      let V := restrictPrefix n '' (pinPreimage m z x.carrier : Set Point)
      change restrictPrefix n a ∈ V ↔ restrictPrefix n b ∈ V
      rw [prefix_eq_iff.mpr hag]

end MathlibExt.MeasureTheory.Talagrand
