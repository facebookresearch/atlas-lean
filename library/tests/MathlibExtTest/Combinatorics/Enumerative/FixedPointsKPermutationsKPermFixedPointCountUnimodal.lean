/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsKPermFixedPointCountUnimodal
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.NormNum

/-!
# Concrete peaks of fixed-point counts

Cycle-type counts force a unique peak for four elements and two cycles, and a two-term
plateau for thirteen elements and ten cycles. Both examples use the unimodality theorem.
The formalisation proves the case `k = 0` separately, since the index interval is then `{0}`.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Corollary 2 (not read; unverified), for `1 ≤ k ≤ n` only.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace FixedPointsKPermutationsKPermFixedPointCountUnimodal

@[expose] public section

open MetaMathlibExt

private lemma count_type (n k : ℕ) (t : Multiset ℕ) (hcard : t.card = k) (hsum : t.sum = n)
    (hunique : ∀ s : Multiset ℕ, s.card = k → s.sum = n → (∀ a ∈ s, 2 ≤ a) → s = t) :
    kPermFixedPointCount n k 0 =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.cycleType = t).card := by
  rw [kPermFixedPointCount, Fintype.card_subtype]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hk, h0⟩
    rw [cycleQuotientCount_eq, h0, Nat.add_zero] at hk
    apply hunique _ hk
    · have hle : σ.cycleType.sum ≤ n := by
        rw [Equiv.Perm.sum_cycleType]
        simpa using Finset.card_le_univ σ.support
      rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin] at h0
      omega
    · exact fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha
  · intro h
    rw [cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, h, hcard, hsum,
      Fintype.card_fin, Nat.sub_self, Nat.add_zero]
    exact ⟨rfl, rfl⟩

private lemma one_cycle (n : ℕ) (hn : 2 ≤ n) :
    kPermFixedPointCount n 1 0 = n.factorial / n := by
  rw [count_type n 1 (n ::ₘ 0) (by simp) (by simp) (by
    intro s hc hs _
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc
    simp only [Multiset.sum_singleton] at hs
    subst a
    rfl)]
  simp [Equiv.Perm.card_of_cycleType, hn]

private lemma four_two : kPermFixedPointCount 4 2 0 = 3 := by
  rw [count_type 4 2 (2 ::ₘ 2 ::ₘ 0) (by simp) (by simp) (by
    intro s hc hs htwo
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
    have ha := htwo a (by simp)
    have hb := htwo b (by simp)
    change a + b = 4 at hs
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    subst a b
    rfl)]
  norm_num [Equiv.Perm.card_of_cycleType, Nat.factorial]

private lemma five_two : kPermFixedPointCount 5 2 0 = 20 := by
  rw [count_type 5 2 (2 ::ₘ 3 ::ₘ 0) (by simp) (by simp) (by
    intro s hc hs htwo
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
    have ha := htwo a (by simp)
    have hb := htwo b (by simp)
    change a + b = 5 at hs
    have hab : a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2 := by omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Multiset.cons_swap _ _ _)]
  norm_num [Equiv.Perm.card_of_cycleType, Nat.factorial]

private lemma six_three : kPermFixedPointCount 6 3 0 = 15 := by
  rw [count_type 6 3 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (by simp) (by simp) (by
    intro s hc hs htwo
    obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hc
    have ha := htwo a (by simp)
    have hb := htwo b (by simp)
    have hc := htwo c (by simp)
    change a + (b + c) = 6 at hs
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    have hc2 : c = 2 := by omega
    subst a b c
    rfl)]
  norm_num [Equiv.Perm.card_of_cycleType, Nat.factorial]

private lemma count_zero (n k j : ℕ)
    (h : ∀ s : Multiset ℕ, s.card + j = k → s.sum + j = n →
      (∀ a ∈ s, 2 ≤ a) → False) : kPermFixedPointCount n k j = 0 := by
  rw [kPermFixedPointCount, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hk, hj⟩ => ?_⟩
  rw [cycleQuotientCount_eq, hj] at hk
  apply h σ.cycleType hk
  · have hle : σ.cycleType.sum ≤ n := by
      rw [Equiv.Perm.sum_cycleType]
      simpa using Finset.card_le_univ σ.support
    rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin] at hj
    omega
  · exact fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha

example : MonotoneOn (kPermFixedPointCount 4 2 ·) (Set.Icc 0 1) ∧
    AntitoneOn (kPermFixedPointCount 4 2 ·) (Set.Icc 1 2) ∧
    ∀ i ≤ 2, kPermFixedPointCount 4 2 i = kPermFixedPointCount 4 2 1 → i = 1 := by
  have h0 := four_two
  have h1 : kPermFixedPointCount 4 2 1 = 8 := by
    rw [kPermFixedPointCount_eq_choose_mul_derangement (by decide), one_cycle 3 (by decide)]
    norm_num [Nat.factorial]
  have h2 : kPermFixedPointCount 4 2 2 = 0 := by
    apply count_zero
    intro s hc hs _
    have h0 : s = 0 := Multiset.card_eq_zero.mp (by omega)
    simp only [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨m, hm, hinc, hdec, hmax⟩ := kPermFixedPointCount_unimodal (n := 4) (k := 2) (by decide)
  have hm1 : m = 1 := by
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | h | rfl
    · have h := hdec (a := 0) (b := 1) ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide)
      change kPermFixedPointCount 4 2 1 ≤ kPermFixedPointCount 4 2 0 at h
      rw [h1, h0] at h
      omega
    · exact h
    · have h := hinc (a := 1) (b := 2) ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (by decide)
      change kPermFixedPointCount 4 2 1 ≤ kPermFixedPointCount 4 2 2 at h
      rw [h1, h2] at h
      omega
  subst m
  refine ⟨hinc, hdec, ?_⟩
  intro i hi heq
  rcases hmax i hi heq with h | h
  · exact h
  · simp only [h, Nat.reduceAdd, h1, h2] at heq
    omega

example : MonotoneOn (kPermFixedPointCount 13 10 ·) (Set.Icc 0 7) ∧
    AntitoneOn (kPermFixedPointCount 13 10 ·) (Set.Icc 7 10) ∧
    ∀ i ≤ 10, kPermFixedPointCount 13 10 i = kPermFixedPointCount 13 10 7 ↔ i = 7 ∨ i = 8 := by
  have h6 : kPermFixedPointCount 13 10 6 = 0 := by
    apply count_zero
    intro s hc hs htwo
    have hbound : s.card * 2 ≤ s.sum := by simpa using Multiset.card_nsmul_le_sum htwo
    omega
  have h7 : kPermFixedPointCount 13 10 7 = 25740 := by
    rw [kPermFixedPointCount_eq_choose_mul_derangement (by decide), six_three]
    decide
  have h8 : kPermFixedPointCount 13 10 8 = 25740 := by
    rw [kPermFixedPointCount_eq_choose_mul_derangement (by decide), five_two]
    decide
  have h9 : kPermFixedPointCount 13 10 9 = 4290 := by
    rw [kPermFixedPointCount_eq_choose_mul_derangement (by decide), one_cycle 4 (by decide)]
    decide
  obtain ⟨m, hm, hinc, hdec, hmax⟩ :=
    kPermFixedPointCount_unimodal (n := 13) (k := 10) (by decide)
  have hmlo : 7 ≤ m := by
    by_contra h
    have h' := hdec (a := 6) (b := 7) ⟨by omega, by decide⟩
      ⟨by omega, by decide⟩ (by decide)
    change kPermFixedPointCount 13 10 7 ≤ kPermFixedPointCount 13 10 6 at h'
    rw [h7, h6] at h'
    omega
  have hmhi : m ≤ 8 := by
    by_contra h
    have h' := hinc (a := 8) (b := 9) ⟨by decide, by omega⟩
      ⟨by decide, by omega⟩ (by decide)
    change kPermFixedPointCount 13 10 8 ≤ kPermFixedPointCount 13 10 9 at h'
    rw [h8, h9] at h'
    omega
  have hm7 : m = 7 := by
    by_contra h
    have hm8 : m = 8 := by omega
    have heq : kPermFixedPointCount 13 10 7 = kPermFixedPointCount 13 10 m := by
      rw [hm8, h7, h8]
    have h' := hmax 7 (by decide) heq
    omega
  subst m
  refine ⟨hinc, hdec, ?_⟩
  intro i hi
  constructor
  · exact hmax i hi
  · rintro (rfl | rfl)
    · rfl
    · rw [h7, h8]

end

end FixedPointsKPermutationsKPermFixedPointCountUnimodal
end MathlibExtTest.Combinatorics.Enumerative
