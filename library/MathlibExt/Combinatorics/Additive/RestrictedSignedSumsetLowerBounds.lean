/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Combinatorics.Additive.SubsetSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds for restricted signed sumsets of nonnegative integers

When $|A| = h$, the restricted signed $h$-fold sumset of $A$ is an affine image of the set of
subset sums of $A$, and $m$ distinct positive integers have at least $m(m+1)/2 + 1$ subset sums.
Each further element, adjoined as a new maximum, adds at least $2h$ signed sums.
-/

open Finset

namespace MetaMathlibExt

namespace card_restrictedSignedSumset_general_lower_bounds

/-- When $|A| = h$, the restricted signed $h$-fold sumset of $A$ has as many elements as the set
of subset sums of $A$. -/
private theorem card_restrictedSignedSumset_self (A : Finset ℤ) :
    (restrictedSignedSumset A.card A).card = A.subsetSum.card := by
  have he : restrictedSignedSumset A.card A =
      A.subsetSum.image fun t => ∑ x ∈ A, x - 2 * t := by
    ext y
    simp only [restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard, mem_powerset,
      mem_subsetSum_iff]
    constructor
    · rintro ⟨⟨B, N⟩, ⟨⟨hBA, hB⟩, hNB⟩, rfl⟩
      obtain rfl : B = A := eq_of_subset_of_card_le hBA hB.ge
      exact ⟨∑ x ∈ N, x, ⟨N, hNB, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨N, hN, rfl⟩, rfl⟩
      exact ⟨⟨A, N⟩, ⟨⟨subset_rfl, rfl⟩, hN⟩, rfl⟩
  rw [he, card_image_of_injective _ fun s t hst => by omega]

/-- For a finite set $A$ of nonnegative integers with $|A| = h$: there are at least
$h(h+1)/2 + 1$ signed sums, or $h(h-1)/2 + 1$ when $0 \in A$. -/
private theorem base (A : Finset ℤ) (hA : ∀ a ∈ A, 0 ≤ a) :
    (A.card : ℤ) * (A.card + 1) + 2 - (if 0 ∈ A then 2 * (A.card : ℤ) else 0) ≤
      2 * ((restrictedSignedSumset A.card A).card : ℤ) := by
  rw [card_restrictedSignedSumset_self]
  have hpos (x : ℤ) (hx : x ∈ A.erase 0) : 0 < x :=
    lt_of_le_of_ne (hA x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm
  have h := card_succ_choose_two_lt_card_subsetSum_of_pos hpos
  rw [subsetSum_erase_zero] at h
  have hbound : ((A.erase 0).card : ℤ) * ((A.erase 0).card + 1) + 2 ≤
      2 * (A.subsetSum.card : ℤ) := by
    have hmul := Nat.add_one_mul_choose_eq (A.erase 0).card 1
    rw [Nat.choose_one_right, one_add_one_eq_two, Nat.mul_comm ((A.erase 0).card + 1)] at hmul
    norm_cast
    omega
  by_cases h0 : 0 ∈ A
  · rw [ite_eq_left h0, ← card_erase_add_one h0]
    push_cast
    linarith only [hbound]
  · simpa [h0] using hbound

/-- The bound for a finite set $A$ of nonnegative integers and $1 \le h \le |A|$, by adjoining
the elements above the $h$ smallest one at a time. -/
private theorem bound (h : ℕ) (hh : 0 < h) (A : Finset ℤ) (hA : ∀ a ∈ A, 0 ≤ a)
    (hk : h ≤ A.card) :
    4 * ((h : ℤ) * A.card - (h : ℤ) ^ 2) + (h : ℤ) * (h + 1) + 2 -
        (if 0 ∈ A then 2 * (h : ℤ) else 0) ≤
      2 * ((restrictedSignedSumset h A).card : ℤ) := by
  induction A using Finset.induction_on_max with
  | empty => simp at hk; omega
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs (x : ℤ) (hx : x ∈ s) : 0 ≤ x := hA x (mem_insert_of_mem hx)
    rw [card_insert_of_notMem has] at hk ⊢
    by_cases hsk : h ≤ s.card
    · have hold := ih hs hsk
      obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hsk
      have hne : (restrictedSignedSumset h s).Nonempty :=
        ⟨∑ x ∈ t, x - 2 * ∑ x ∈ (∅ : Finset ℤ), x, mem_image.mpr ⟨⟨t, ∅⟩,
          mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hts, htc⟩, mem_powerset.mpr (empty_subset _)⟩, rfl⟩⟩
      have hgrow := card_restrictedSignedSumset_insert hs hlt hne
      have hgrowZ : ((restrictedSignedSumset h s).card : ℤ) + 2 * h ≤
          (restrictedSignedSumset h (insert a s)).card := by exact_mod_cast hgrow
      obtain ⟨x, hx⟩ : s.Nonempty := card_pos.mp (by omega)
      have ha0 : a ≠ 0 := fun he => by
        have := hlt x hx
        have := hs x hx
        omega
      have hmem : (0 ∈ insert a s) ↔ 0 ∈ s := by
        simp only [mem_insert, or_iff_right_iff_imp]
        exact fun he => (ha0 he.symm).elim
      simp only [hmem]
      split_ifs at hold ⊢ <;> push_cast <;> nlinarith only [hold, hgrowZ]
    · have hc : (insert a s).card = h := by rw [card_insert_of_notMem has]; omega
      have hb := base (insert a s) hA
      rw [hc] at hb
      have hc' : ((s.card + 1 : ℕ) : ℤ) = h := by exact_mod_cast (show s.card + 1 = h by omega)
      rw [hc']
      split_ifs at hb ⊢ <;> nlinarith only [hb]

end card_restrictedSignedSumset_general_lower_bounds

open card_restrictedSignedSumset_general_lower_bounds

/-- **Lower bounds for restricted signed sumsets of nonnegative integers.** Let $h$ and $k$ be
integers with $1 \le h \le k$, let $A$ be a set of $k$ nonnegative integers, and write
$h^{\wedge}_{\pm} A$ for the restricted signed $h$-fold sumset of $A$. If $0 \notin A$, then
$2|h^{\wedge}_{\pm} A| \ge 4(hk - h^2) + h(h+1) + 2$; if $0 \in A$, then
$2|h^{\wedge}_{\pm} A| \ge 4(hk - h^2) + h(h-1) + 2$.

The source states these bounds divided by $2$. Its remark that they are optimal for
$h = 1$, $h = 2$ and $h = k$ is not formalized.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 1. -/
public theorem card_restrictedSignedSumset_general_lower_bounds
    (h k : ℕ) (A : Finset ℤ) (hh : 0 < h) (hk : h ≤ k) (hcard : A.card = k)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) :
    (0 ∉ A →
      2 * ((restrictedSignedSumset h A).card : ℤ) ≥
        4 * ((h : ℤ) * k - (h : ℤ) ^ 2) + (h : ℤ) * (h + 1) + 2) ∧
    (0 ∈ A →
      2 * ((restrictedSignedSumset h A).card : ℤ) ≥
        4 * ((h : ℤ) * k - (h : ℤ) ^ 2) + (h : ℤ) * (h - 1) + 2) := by
  subst hcard
  have hb := bound h hh A hnonneg hk
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · simp only [h0, ↓reduceIte, sub_zero] at hb
    exact hb
  · simp only [h0, ↓reduceIte] at hb
    linarith

end MetaMathlibExt
