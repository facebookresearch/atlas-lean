/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting retained disjoint pairs

The mixed second moment of disjoint pair indicators gives a finite lower-tail bound on the
number of pairs entirely contained in a uniform subset.
-/

open Finset
namespace Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem card_supersets (A : Finset V) :
    (univ.filter fun S : Finset V ↦ A ⊆ S).card = 2 ^ (Fintype.card V - A.card) := by
  have he : (univ.filter fun S : Finset V ↦ A ⊆ S) = Icc A univ := by ext S; simp
  rw [he, card_Icc_finset (subset_univ _), card_univ]

private def hit (A S : Finset V) : ℤ := if A ⊆ S then 1 else 0

private theorem hit_sum (A : Finset V) :
    (∑ S : Finset V, hit A S) = 2 ^ (Fintype.card V - A.card) := by
  have he := congrArg (fun t : ℕ ↦ (t : ℤ)) (card_supersets A)
  rw [card_filter] at he
  simpa [hit] using he

omit [Fintype V] in
private theorem hit_product (A B S : Finset V) : hit A S * hit B S = hit (A ∪ B) S := by
  by_cases hA : A ⊆ S <;> by_cases hB : B ⊆ S <;> simp [hit, union_subset_iff, hA, hB]

omit [Fintype V] in
private theorem hits_eq (F : Finset (Finset V)) (S : Finset V) :
    ((F.filter (· ⊆ S)).card : ℤ) = ∑ A ∈ F, hit A S := by
  rw [card_filter]
  push_cast
  rfl

/-- For disjoint pairs in an `m`-element ambient set (`m ≥ 4`), the centred sum of squares of
four times the number of retained pairs is `3 |F| 2^m` over all samples. -/
public theorem sum_sq_retained_pairs (F : Finset (Finset V)) (hpair : ∀ A ∈ F, A.card = 2)
    (hdis : (F : Set (Finset V)).PairwiseDisjoint id) (hm : 4 ≤ Fintype.card V) :
    (∑ S : Finset V, (4 * ((F.filter (· ⊆ S)).card : ℤ) - (F.card : ℤ)) ^ 2) =
      3 * (F.card : ℤ) * 2 ^ Fintype.card V := by
  let m := Fintype.card V
  let z (S : Finset V) := ((F.filter (· ⊆ S)).card : ℤ)
  have hz (S) : z S = ∑ A ∈ F, hit A S := hits_eq F S
  have h₁ : ∑ S : Finset V, z S = F.card * (2 : ℤ) ^ (m - 2) := by
    simp_rw [hz, sum_comm (s := (univ : Finset (Finset V))) (t := F), hit_sum]
    simpa only [sum_const, nsmul_eq_mul] using sum_congr (s₁ := F) rfl
      (fun A ha ↦ congrArg (fun k ↦ (2 : ℤ) ^ (m - k)) (hpair A ha))
  have h₂ : ∑ S : Finset V, z S ^ 2 =
      F.card * ((2 : ℤ) ^ (m - 2) + (F.card - 1 : ℤ) * 2 ^ (m - 4)) := by
    have expand (S) : z S ^ 2 = ∑ A ∈ F, ∑ B ∈ F, hit (A ∪ B) S := by
      simp only [hz, sq, sum_mul, mul_sum, hit_product]
      exact sum_comm
    simp_rw [expand, sum_comm (s := (univ : Finset (Finset V))) (t := F), hit_sum]
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro A ha
    rw [← add_sum_erase _ _ ha, union_self, hpair A ha]
    congr 1
    have he : ∀ B ∈ F.erase A, (A ∪ B).card = 4 := by
      intro B hB
      obtain ⟨hne, hb⟩ := mem_erase.mp hB
      rw [card_union_of_disjoint (show Disjoint A B from hdis ha hb hne.symm),
        hpair A ha, hpair B hb]
    rw [sum_congr rfl (fun B hB ↦ congrArg (fun k ↦ (2 : ℤ) ^ (m - k)) (he B hB)),
      sum_const, nsmul_eq_mul, card_erase_of_mem ha, Nat.cast_sub (card_pos.mpr ⟨A, ha⟩)]
    rfl
  have hpow : (2 : ℤ) ^ m = 16 * 2 ^ (m - 4) := by
    conv_lhs => rw [show m = (m - 4) + 4 by dsimp [m]; omega, pow_add]
    ring
  have hpow' : (2 : ℤ) ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    rw [show m - 2 = (m - 4) + 2 by dsimp [m]; omega, pow_add]
    ring
  change (∑ S : Finset V, (4 * z S - (F.card : ℤ)) ^ 2) = 3 * (F.card : ℤ) * 2 ^ m
  simp_rw [show ∀ a b : ℤ, (4 * a - b) ^ 2 = 16 * a ^ 2 - (8 * b) * a + b ^ 2 by intros; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h₁, h₂, sum_const, nsmul_eq_mul]
  simp only [card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
  change 16 * _ - _ + (2 : ℤ) ^ m * _ = _
  rw [hpow, hpow']
  ring

/-- For disjoint pairs, the fraction of subsets retaining at most two ninths of the pairs
is at most `243 / |F|`. This denominator-free bound also holds for an empty family. -/
public theorem card_lower_tail_two_ninths (F : Finset (Finset V)) (hpair : ∀ A ∈ F, A.card = 2)
    (hdis : (F : Set (Finset V)).PairwiseDisjoint id) (hm : 4 ≤ Fintype.card V) :
    F.card * (univ.filter fun S : Finset V ↦ 9 * (F.filter (· ⊆ S)).card ≤ 2 * F.card).card ≤
      243 * 2 ^ Fintype.card V := by
  let B := univ.filter fun S : Finset V ↦ 9 * (F.filter (· ⊆ S)).card ≤ 2 * F.card
  let d (S : Finset V) := 4 * ((F.filter (· ⊆ S)).card : ℤ) - (F.card : ℤ)
  have hz (S) (hs : S ∈ B) : (F.card : ℤ) ^ 2 ≤ 81 * d S ^ 2 := by
    have hi := (mem_filter.mp hs).2
    have h : (F.card : ℤ) ≤ 9 * (-d S) := by dsimp [d]; omega
    have ha : (F.card : ℤ) ^ 2 ≤ (9 * (-d S)) ^ 2 := pow_le_pow_left₀ (by positivity) h _
    linarith only [ha]
  have hsum : (B.card : ℤ) * (F.card : ℤ) ^ 2 ≤ 81 * ∑ S : Finset V, d S ^ 2 := calc
    _ = ∑ _ ∈ B, (F.card : ℤ) ^ 2 := by simp
    _ ≤ ∑ S ∈ B, 81 * d S ^ 2 := sum_le_sum hz
    _ ≤ ∑ S : Finset V, 81 * d S ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ ↦ by positivity)
    _ = _ := (mul_sum ..).symm
  rw [show (∑ S : Finset V, d S ^ 2) = _ from sum_sq_retained_pairs F hpair hdis hm] at hsum
  change F.card * B.card ≤ _
  by_cases h : F.card = 0
  · simp [h]
  · refine Nat.le_of_mul_le_mul_left (c := F.card) ?_ (by omega)
    have ht : F.card * (F.card * B.card) ≤ F.card * (243 * (2 : ℕ) ^ Fintype.card V) := by
      exact_mod_cast (show (F.card : ℤ) * (F.card * (B.card : ℤ)) ≤
        F.card * (243 * (2 : ℤ) ^ Fintype.card V) by
        linarith only [hsum])
    exact ht

end Finset
