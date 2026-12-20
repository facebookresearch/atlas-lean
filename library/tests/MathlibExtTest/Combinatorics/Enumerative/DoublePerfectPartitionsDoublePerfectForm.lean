/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectForm

/-!
# Tests for Lee's form of double-perfect partitions

These tests specialize Lee's form to partitions with four ones, with several twos,
and with a nonempty scaled tail.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Proposition 1 (Lee), display (3) (`integers-2025-A109-prop-1`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectForm

open MetaMathlibExt

private theorem count_small_map (B : ℕ) (hB : 3 ≤ B) (s : Multiset ℕ) (a : ℕ)
    (ha : 1 ≤ a) (ha₂ : a ≤ 2) : (s.map (B * ·)).count a = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro hm
  obtain ⟨x, _, he⟩ := Multiset.mem_map.mp hm
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [Nat.mul_zero] at he
    omega
  · have hh := Nat.le_mul_of_pos_right B hx
    omega

private theorem shape_counts (l : Multiset ℕ) (q₁ q₂ : ℕ) (qs : List ℕ)
    (h₁ : 2 ≤ q₁) (h₂ : 1 ≤ q₂)
    (he : l = Multiset.replicate q₁ 1 + Multiset.replicate q₂ 2 +
      (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 2 * q₂ - 1) * ·)) :
    l.count 1 = q₁ ∧ l.count 2 = q₂ := by
  have hB : 3 ≤ q₁ + 2 * q₂ - 1 := by omega
  constructor
  · have ht := count_small_map (q₁ + 2 * q₂ - 1) hB
      (perfectPartitionOfFactorization (qs.map (· + 1))) 1 (by decide) (by decide)
    have hc := congrArg (Multiset.count 1) he
    simpa [Multiset.count_replicate, ht] using hc
  · have ht := count_small_map (q₁ + 2 * q₂ - 1) hB
      (perfectPartitionOfFactorization (qs.map (· + 1))) 2 (by decide) (by decide)
    have hc := congrArg (Multiset.count 2) he
    simpa [Multiset.count_replicate, ht] using hc

example : ∃ qs : List ℕ, (∀ q ∈ qs, 1 ≤ q) ∧
    ({1, 1, 1, 1, 2} : Multiset ℕ) = Multiset.replicate 4 1 + Multiset.replicate 1 2 +
      (perfectPartitionOfFactorization (qs.map (· + 1))).map (5 * ·) := by
  have hl : IsDoublePerfectOfOrder 1 6 {1, 1, 1, 1, 2} := by
    unfold IsDoublePerfectOfOrder subpartitionCount
    decide
  obtain ⟨q₁, q₂, qs, h₁, h₂, hqs, hcond, he⟩ := doublePerfect_form 6 (by decide) _ hl
  obtain ⟨hc₁, _⟩ := shape_counts _ q₁ q₂ qs h₁ h₂ he
  have hq₁ : q₁ = 4 := by
    have hc : ({1, 1, 1, 1, 2} : Multiset ℕ).count 1 = 4 := by decide
    omega
  subst q₁
  have hq₂ := hcond (by decide)
  subst q₂
  exact ⟨qs, hqs, he⟩

example : ∃ qs : List ℕ, (∀ q ∈ qs, 1 ≤ q) ∧
    ({1, 1, 1, 2, 2} : Multiset ℕ) = Multiset.replicate 3 1 + Multiset.replicate 2 2 +
      (perfectPartitionOfFactorization (qs.map (· + 1))).map (6 * ·) := by
  have hl : IsDoublePerfectOfOrder 1 7 {1, 1, 1, 2, 2} := by
    unfold IsDoublePerfectOfOrder subpartitionCount
    decide
  obtain ⟨q₁, q₂, qs, h₁, h₂, hqs, _, he⟩ := doublePerfect_form 7 (by decide) _ hl
  obtain ⟨hc₁, hc₂⟩ := shape_counts _ q₁ q₂ qs h₁ h₂ he
  have hq₁ : q₁ = 3 := by
    have hc : ({1, 1, 1, 2, 2} : Multiset ℕ).count 1 = 3 := by decide
    omega
  have hq₂ : q₂ = 2 := by
    have hc : ({1, 1, 1, 2, 2} : Multiset ℕ).count 2 = 2 := by decide
    omega
  subst q₁ q₂
  exact ⟨qs, hqs, he⟩

example : ∃ qs : List ℕ, qs ≠ [] ∧ (∀ q ∈ qs, 1 ≤ q) ∧
    ({1, 1, 2, 3, 6} : Multiset ℕ) = Multiset.replicate 2 1 + Multiset.replicate 1 2 +
      (perfectPartitionOfFactorization (qs.map (· + 1))).map (3 * ·) := by
  have hl : IsDoublePerfectOfOrder 1 13 {1, 1, 2, 3, 6} := by
    unfold IsDoublePerfectOfOrder subpartitionCount
    decide
  obtain ⟨q₁, q₂, qs, h₁, h₂, hqs, _, he⟩ := doublePerfect_form 13 (by decide) _ hl
  obtain ⟨hc₁, hc₂⟩ := shape_counts _ q₁ q₂ qs h₁ h₂ he
  have hq₁ : q₁ = 2 := by
    have hc : ({1, 1, 2, 3, 6} : Multiset ℕ).count 1 = 2 := by decide
    omega
  have hq₂ : q₂ = 1 := by
    have hc : ({1, 1, 2, 3, 6} : Multiset ℕ).count 2 = 1 := by decide
    omega
  subst q₁ q₂
  have hne : qs ≠ [] := by
    intro hz
    have hn : ({1, 1, 2, 3, 6} : Multiset ℕ) ≠
        Multiset.replicate 2 1 + Multiset.replicate 1 2 := by decide
    apply hn
    simpa [hz, perfectPartitionOfFactorization] using he
  exact ⟨qs, hne, hqs, he⟩

end MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectForm
