/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RestrictedSumset
import MathlibExt.Combinatorics.Additive.RestrictedSumsetCardinality
import MathlibExt.Combinatorics.Additive.VosperTheorem

open MetaMathlibExt Finset

-- For these examples, enumerate the distinct pairs using the public binary sumset API.
private lemma pair_sums (A : Finset ℤ) :
    restrictedSumset 2 A = A.offDiag.image (fun p => p.1 + p.2) := by
  rw [← A.restrictedSumset_eq_metaMathlibExt_two]
  ext x
  rw [Finset.mem_restrictedSumset]
  simp only [mem_image, Prod.exists, mem_offDiag]
  constructor
  · rintro ⟨a, ha, b, hb, hab, hx⟩
    exact ⟨a, b, ⟨ha, hb, hab⟩, hx⟩
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, hx⟩
    exact ⟨a, ha, b, hb, hab, hx⟩

-- A translated step-two progression has exactly seven distinct pair sums.
example : restrictedSumset 2 ({-3, -1, 1, 3, 5} : Finset ℤ) = {-4, -2, 0, 2, 4, 6, 8} := by
  rw [pair_sums]
  decide

example : (({-3, -1, 1, 3, 5} : Finset ℤ) : Set ℤ).IsAPOfLengthWith 5 (-3) 2 := by
  exact isAPOfLengthWith_of_image_eq {-3, -1, 1, 3, 5} (-3) 2 (by decide)

-- Breaking the last gap gives nine pair sums instead of seven.
example : restrictedSumset 2 ({0, 1, 2, 3, 6} : Finset ℤ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by
  rw [pair_sums]
  decide

example : ¬ (({0, 1, 2, 3, 6} : Finset ℤ) : Set ℤ).IsAPOfLength 5 := by
  intro hap
  obtain ⟨a, d, hd⟩ := hap.eq
  have repr (x : ℤ) (hx : x ∈ ({0, 1, 2, 3, 6} : Finset ℤ)) :
      ∃ i : ℕ, i < 5 ∧ a + (i : ℤ) * d = x := by
    have hx' : x ∈ (({0, 1, 2, 3, 6} : Finset ℤ) : Set ℤ) := hx
    rw [hd] at hx'
    obtain ⟨i, hi, hxi⟩ := hx'
    change (i : ℕ∞) < ((5 : ℕ) : ℕ∞) at hi
    exact ⟨i, ENat.natCast_lt_natCast.mp hi, by simpa only [nsmul_eq_mul] using hxi⟩
  obtain ⟨i, hi, hi₀⟩ := repr 0 (by decide)
  obtain ⟨j, hj, hj₁⟩ := repr 1 (by decide)
  obtain ⟨k, hk, hk₆⟩ := repr 6 (by decide)
  have hunit : d * ((j : ℤ) - i) = 1 := by rw [mul_comm, sub_mul]; omega
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with rfl | rfl <;>
    simp only [mul_one, mul_neg] at hi₀ hk₆ <;> omega

-- At `h = |A| = 1`, there is just the singleton's sum.
example : restrictedSumset 1 ({-7} : Finset ℤ) = {-7} := by
  ext x
  simp only [mem_restrictedSumset_iff, sum_singleton, mem_singleton]
  constructor
  · rintro ⟨c, -, hc, hx⟩
    simpa [hc] using hx
  · rintro rfl
    exact ⟨fun _ => 1, by simp, rfl, by simp⟩

-- Client use of the equality characterization; the data and sharp count above are independent.
example : ∃ a d : ℤ, 0 < d ∧
    (({-3, -1, 1, 3, 5} : Finset ℤ) : Set ℤ).IsAPOfLengthWith 5 a d := by
  let A : Finset ℤ := {-3, -1, 1, 3, 5}
  have hc : A.card = 5 := by decide
  have ht := (card_restrictedSumset_ge_and_eq_iff_ap 2 A (by decide) (by decide) (by decide)).2
    (by decide) (by decide) (by decide)
  rw [hc] at ht
  apply ht.mp
  rw [pair_sums]
  decide

-- Independently enumerate five-element subsets: the only one is the entire set, summing to 12.
example : (({0, 1, 2, 3, 6} : Finset ℤ).powersetCard 5).image (fun B ↦ ∑ x ∈ B, x) =
    {12} := by decide

-- The lower bound applies at the endpoint h = |A|, even when A is not a progression.
example :
    let A : Finset ℤ := {0, 1, 2, 3, 6}
    (1 : ℤ) ≤ (restrictedSumset 5 A).card := by
  intro A
  have hc : A.card = 5 := by decide
  calc
    (1 : ℤ) = (5 : ℤ) * A.card - (5 : ℤ) ^ 2 + 1 := by rw [hc]; decide
    _ ≤ _ := (card_restrictedSumset_ge_and_eq_iff_ap 5 A (by decide) (by decide) (by decide)).1

-- Independently enumerate triple sums for the same step-two progression.
example : (({-3, -1, 1, 3, 5} : Finset ℤ).powersetCard 3).image (fun B ↦ ∑ x ∈ B, x) =
    {-3, -1, 1, 3, 5, 7, 9} := by decide

-- In the reverse direction of the characterization, the progression gives equality at h = k - 2.
example :
    let A : Finset ℤ := {-3, -1, 1, 3, 5}
    ((restrictedSumset 3 A).card : ℤ) = 7 := by
  intro A
  have hc : A.card = 5 := by decide
  have hap : (A : Set ℤ).IsAPOfLengthWith 5 (-3) 2 :=
    isAPOfLengthWith_of_image_eq A (-3) 2 (by decide)
  have ht := (card_restrictedSumset_ge_and_eq_iff_ap 3 A (by decide) (by decide) (by decide)).2
    (by decide) (by decide) (by decide)
  rw [hc] at ht
  calc
    _ = (3 : ℤ) * 5 - (3 : ℤ) ^ 2 + 1 := ht.mpr ⟨-3, 2, by decide, hap⟩
    _ = 7 := by decide
