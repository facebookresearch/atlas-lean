/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RichDiversity
public import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-!
# Counting sets with few common neighbours

Double-counting the deletions from an exceptional set retains the multiplicity of each set.
A nonexceptional set can be extended to an exceptional one only by a low-degree vertex into
its common neighbourhood.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- The `j`-subsets of `U` whose common neighbourhood in `U` has size strictly below
`U.card / q^j`, using a cross-multiplied comparison. -/
@[expose] public def poorCommon {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (q j : ℕ) : Finset (Finset V) :=
  (U.powersetCard j).filter fun A => q ^ j * (common G U A).card < U.card

private theorem one_more {V : Type*} [DecidableEq V] {A B : Finset V} (hAB : A ⊆ B)
    (hc : B.card = A.card + 1) : ∃ v ∈ B, B = insert v A := by
  have hsd : (B \ A).card = 1 := by rw [card_sdiff_of_subset hAB, hc]; omega
  obtain ⟨v, hv⟩ := card_eq_one.mp hsd
  have h := sdiff_union_of_subset hAB
  rw [hv, singleton_union] at h
  exact ⟨v, h ▸ mem_insert_self _ _, h.symm⟩

private theorem recurrence {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {d q b j : ℕ} (hr : RichOn G U d q b) (hd : q ^ j ≤ d) :
    (j + 1) * (poorCommon G U q (j + 1)).card ≤
      (poorCommon G U q j).card * U.card + (U.powersetCard j).card * b := by
  let S := U.powersetCard j
  let B := poorCommon G U q (j + 1)
  let bad (A : Finset V) := q ^ j * (common G U A).card < U.card
  have hbelow (Y : Finset V) (hY : Y ∈ B) : (S.filter (· ⊆ Y)).card = j + 1 := by
    obtain ⟨hYU, hc⟩ := mem_powersetCard.mp (mem_filter.mp hY).1
    have heq : S.filter (· ⊆ Y) = Y.powersetCard j := by
      ext A
      simp only [S, mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hYU, h.2⟩, h.1⟩⟩
    rw [heq, card_powersetCard, hc, Nat.choose_succ_self_right]
  have hrow (A : Finset V) (hA : A ∈ S) :
      (B.filter (A ⊆ ·)).card ≤ (if bad A then U.card else 0) + b := by
    let W := common G U A
    let thin := thinVertices G.Adj U W q
    let pool := if bad A then U else thin
    have hsub : B.filter (A ⊆ ·) ⊆ pool.image (insert · A) := by
      intro Y hY
      obtain ⟨hbY, hAY⟩ := mem_filter.mp hY
      obtain ⟨hpY, hexc⟩ := mem_filter.mp hbY
      obtain ⟨hYU, hcY⟩ := mem_powersetCard.mp hpY
      obtain ⟨v, hvY, he⟩ := one_more hAY (hcY.trans (by rw [(mem_powersetCard.mp hA).2]))
      refine mem_image.mpr ⟨v, ?_, he.symm⟩
      dsimp only [pool]
      split
      · exact hYU hvY
      · rename_i hn
        have hgood : U.card ≤ q ^ j * W.card := le_of_not_gt hn
        rw [he, common_insert, pow_succ, Nat.mul_assoc] at hexc
        exact mem_filter.mpr ⟨hYU hvY, Nat.lt_of_mul_lt_mul_left (hexc.trans_le hgood)⟩
    have hc := (card_le_card hsub).trans card_image_le
    by_cases ha : bad A
    · simpa only [pool, ite_eq_left ha] using hc.trans (Nat.le_add_right pool.card b)
    · have hg : U.card ≤ q ^ j * W.card := le_of_not_gt ha
      have hh := hr W (filter_subset _ _) (hg.trans (Nat.mul_le_mul_right _ hd))
      rw [ite_eq_right ha, zero_add]
      exact hc.trans (by simpa only [pool, ite_eq_right ha] using
        (card_le_card (s := thin) subset_union_left).trans hh)
  have htranspose := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun A Y : Finset V => A ⊆ Y) (s := S) (t := B)
  change (∑ A ∈ S, (B.filter (A ⊆ ·)).card) = ∑ Y ∈ B, (S.filter (· ⊆ Y)).card at htranspose
  calc
    _ = ∑ Y ∈ B, (S.filter (· ⊆ Y)).card := by rw [sum_congr rfl hbelow]; simp [B, mul_comm]
    _ = _ := htranspose.symm
    _ ≤ ∑ A ∈ S, ((if bad A then U.card else 0) + b) := sum_le_sum hrow
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [S, bad, poorCommon]

/-- In a set `U` rich at denominators `d,q` with `b` exceptions, if `1 ≤ q` and `q^j ≤ d`,
at most `b * U.card^j` of its `(j+1)`-subsets have fewer than `U.card / q^(j+1)` common
neighbours in `U`. -/
public theorem poorCommon_card_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {d q b : ℕ} (hr : RichOn G U d q b) (hq : 1 ≤ q)
    (j : ℕ) (hd : q ^ j ≤ d) : (poorCommon G U q (j + 1)).card ≤ b * U.card ^ j := by
  induction j with
  | zero =>
    have h := recurrence G U hr hd
    have he : poorCommon G U q 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨hp, hb⟩ := mem_filter.mp hA
      have hAe : A = ∅ := card_eq_zero.mp (mem_powersetCard.mp hp).2
      simp [hAe, common] at hb
    simpa [he] using h
  | succ j ih =>
    have hp := ih ((Nat.pow_le_pow_right hq (Nat.le_succ j)).trans hd)
    have hn := Nat.mul_le_mul_right U.card hp
    have h := recurrence G U hr hd
    have hpow : (U.powersetCard (j + 1)).card * b ≤ U.card ^ (j + 1) * b := by
      rw [card_powersetCard]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow ..)
    have hlow : 2 * (poorCommon G U q (j + 1 + 1)).card ≤ _ :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ j + 1 + 1)).trans h
    rw [pow_succ U.card j] at hpow ⊢
    nlinarith only [hn, hpow, hlow]

end MathlibExt.GraphTheory.RamseyInducedSizes
