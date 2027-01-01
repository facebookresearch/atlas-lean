/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Pairing opposite integer weights

The signed total measures how much of the absolute mass may be concentrated on one side of
zero. The remaining mass forces a matching between positive and negative entries.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Two disjoint finite sets `P,N` can be paired across the two sides in exactly
`min P.card N.card` disjoint pairs. -/
public theorem cross_pairs {V : Type*} [DecidableEq V] (P N : Finset V) (hd : Disjoint P N) :
    ∃ F : Finset (Finset V), F.card = min P.card N.card ∧ (F : Set (Finset V)).Pairwise Disjoint ∧
      ∀ D ∈ F, ∃ p ∈ P, ∃ n ∈ N, D = {p, n} := by
  classical
  obtain ⟨A, hA, hcA⟩ := exists_subset_card_eq (min_le_left P.card N.card)
  obtain ⟨B, hB, hcB⟩ := exists_subset_card_eq (min_le_right P.card N.card)
  let e : ↥A ≃ ↥B := Fintype.equivOfCardEq
    (by simpa only [Fintype.card_coe] using hcA.trans hcB.symm)
  let pair (i : A) : Finset V := {i.val, (e i).val}
  have hpn (i j : A) : i.val ≠ (e j).val := fun h =>
    disjoint_left.mp hd (hA i.property) (h ▸ hB (e j).property)
  have hinj : Function.Injective pair := by
    intro i j he
    have hi : i.val ∈ pair i := mem_insert_self _ _
    rw [he] at hi
    rcases mem_insert.mp hi with hv | hv
    · exact Subtype.ext hv
    · exact (hpn i j (mem_singleton.mp hv)).elim
  refine ⟨univ.image pair, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hcA]
  · intro D hD E hE hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hD
    obtain ⟨j, _, rfl⟩ := mem_image.mp hE
    have hij : i ≠ j := fun h => hne (congrArg pair h)
    have hpos : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hneg : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    apply disjoint_left.mpr
    intro v hv hv'
    simp only [pair, mem_insert, mem_singleton] at hv hv'
    rcases hv with rfl | rfl
    · exact hv'.elim hpos (hpn i j)
    · exact hv'.elim (hpn j i).symm hneg
  · intro D hD
    obtain ⟨i, _, rfl⟩ := mem_image.mp hD
    exact ⟨i, hA i.property, e i, hB (e i).property, rfl⟩

/-- For integer weights bounded in absolute value by `k` on `U`, there is a disjoint family
of pairs in `U`, each with unequal weights, such that twice `k` times its size is at least the
number of nonzero entries minus the absolute value of the signed total. -/
public theorem exists_unequal_pairs {V : Type*} [DecidableEq V] (U : Finset V) (w : V → ℤ)
    {k : ℤ} (hw : ∀ v ∈ U, |w v| ≤ k) :
    ∃ F : Finset (Finset V), (F : Set (Finset V)).Pairwise Disjoint ∧
      (∀ D ∈ F, D ⊆ U ∧ ∃ a b, D = {a, b} ∧ w a ≠ w b) ∧
      ((U.filter fun v => w v ≠ 0).card : ℤ) - |∑ v ∈ U, w v| ≤ 2 * k * F.card := by
  let P := U.filter fun v => 0 < w v
  let N := U.filter fun v => w v < 0
  have hdis : Disjoint P N := disjoint_left.mpr fun _ hp hn =>
    (mem_filter.mp hp).2.not_gt (mem_filter.mp hn).2
  obtain ⟨F, hFc, hFd, hF⟩ := cross_pairs P N hdis
  refine ⟨F, hFd, ?_, ?_⟩
  · intro D hD
    obtain ⟨p, hp, n, hn, rfl⟩ := hF D hD
    obtain ⟨hpU, hpw⟩ := mem_filter.mp hp
    obtain ⟨hnU, hnw⟩ := mem_filter.mp hn
    exact ⟨insert_subset hpU (singleton_subset_iff.mpr hnU), p, n, rfl, (hnw.trans hpw).ne.symm⟩
  let sp := ∑ v ∈ P, w v
  let sn := ∑ v ∈ N, -w v
  have hsp : sp ≤ (P.card : ℤ) * k := by
    calc
      _ ≤ ∑ _v ∈ P, k := sum_le_sum fun v hv => (le_abs_self _).trans (hw v (mem_filter.mp hv).1)
      _ = _ := by simp
  have hsn : sn ≤ (N.card : ℤ) * k := by
    calc
      _ ≤ ∑ _v ∈ N, k := sum_le_sum fun v hv => (neg_le_abs _).trans (hw v (mem_filter.mp hv).1)
      _ = _ := by simp
  have hsign : ∑ v ∈ U, w v = sp - sn := by
    dsimp only [sp, sn, P, N]
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    split <;> split <;> omega
  have hr : ((U.filter fun v => w v ≠ 0).card : ℤ) ≤ sp + sn := by
    dsimp only [sp, sn, P, N]
    rw [← sum_boole, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    split <;> split <;> split <;> omega
  rw [hsign, hFc, Nat.cast_min]
  rcases le_total (P.card : ℤ) N.card with h | h
  · rw [min_eq_left h]
    linarith [neg_le_abs (sp - sn)]
  · rw [min_eq_right h]
    linarith [le_abs_self (sp - sn)]

end MathlibExt.GraphTheory.RamseyInducedSizes
