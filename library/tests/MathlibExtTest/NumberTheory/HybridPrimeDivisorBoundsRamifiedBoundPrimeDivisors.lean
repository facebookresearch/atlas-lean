/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsRamifiedBoundPrimeDivisors

/-!
# Bounds for four prime divisors of a cube minus one

For `n = 3`, the two classes start with `2, 3, 5` and `7, 13, 19`. The bound on the
base is at least 12 when 3 divides the difference and at least 11 otherwise.
-/

namespace MathlibExtTest.NumberTheory.HybridPrimeDivisorBoundsRamifiedBoundPrimeDivisors

open Finset

private abbrev primeClass (j : ℕ) : ℕ → Prop :=
  fun q => q.Prime ∧ (j = 0 ∨ Nat.ModEq 3 q 1) ∧ ∀ _s ∈ Ioc j 1, ¬ Nat.ModEq 3 q 1

example {x : ℕ} (hx : 1 < x) (hcard : (x ^ 3 - 1).primeFactors.card = 4) :
    (if 3 ∣ x ^ 3 - 1 then 12 else 11) ≤ x := by
  have h2 : Nat.nth (primeClass 0) 0 = 2 :=
    Nat.nth_count (p := primeClass 0) (n := 2) (by decide)
  have h3 : Nat.nth (primeClass 0) 1 = 3 :=
    Nat.nth_count (p := primeClass 0) (n := 3) (by decide)
  have h5 : Nat.nth (primeClass 0) 2 = 5 :=
    Nat.nth_count (p := primeClass 0) (n := 5) (by decide)
  have h7 : Nat.nth (primeClass 1) 0 = 7 :=
    Nat.nth_count (p := primeClass 1) (n := 7) (by decide)
  have h13 : Nat.nth (primeClass 1) 1 = 13 :=
    Nat.nth_count (p := primeClass 1) (n := 13) (by decide)
  have h19 : Nat.nth (primeClass 1) 2 = 19 :=
    Nat.nth_count (p := primeClass 1) (n := 19) (by decide)
  obtain ⟨k, hsum, hpos, hbound⟩ := MetaMathlibExt.ramified_bound_prime_divisors
    1 (fun _ => 3) (fun _ => 1) (fun _ _ => Nat.prime_three)
    (by simp [StrictMonoOn]) (fun _ _ => by decide) hx (α := 1) (by decide) 0 (by decide) 1 h3
  have htotal : k 0 + k 1 = 4 := by simpa [sum_range_succ, hcard] using hsum
  let R (j n : ℕ) := ∏ i ∈ range n, Nat.nth (primeClass j) i
  have lower (j n : ℕ) (hj : j ≤ 1) (hn : n ≤ k j) : R j n ≤ R j (k j) :=
    prod_le_prod_of_subset_of_one_le (range_mono hn)
      (fun i hi _ => hpos j hj i (mem_range.mp hi))
  rw [Icc_self, prod_singleton, pow_one] at hbound
  split
  next hd =>
    rw [ite_eq_left hd] at hbound
    obtain ⟨hk, hb⟩ := hbound
    let A := if k 0 ≤ 1 then 3 * R 0 (k 0 - 1) else R 0 (k 0)
    have h0 : 1 + A ≤ x := by
      have h := hb 0 (by decide)
      rw [prod_range_one, ite_eq_left rfl, Icc_eq_empty_of_lt (by decide), prod_empty, pow_one] at h
      exact h
    have h1 : 1 + A * (3 * R 1 (k 1)) ≤ x ^ 3 := by
      have h := hb 1 le_rfl
      rw [prod_range_succ, prod_range_one, ite_eq_left rfl, ite_eq_right one_ne_zero,
        ite_eq_left rfl, Icc_self, prod_singleton] at h
      exact h
    by_contra! hx'
    have hc : x ^ 3 ≤ 11 ^ 3 := Nat.pow_le_pow_left (by omega) _
    rcases show k 0 = 1 ∨ k 0 = 2 ∨ 3 ≤ k 0 by omega with h | h | h
    · have h' : k 1 = 3 := by omega
      simp [A, R, h, h', prod_range_succ, h7, h13, h19] at h1
      omega
    · have h' : k 1 = 2 := by omega
      simp [A, R, h, h', prod_range_succ, h2, h3, h7, h13] at h1
      omega
    · have hl := lower 0 3 (by decide) h
      have he : R 0 3 = 30 := by simp [R, prod_range_succ, h2, h3, h5]
      rw [show A = R 0 (k 0) from ite_eq_right (by omega)] at h0
      omega
  next hd =>
    rw [ite_eq_right hd] at hbound
    obtain ⟨hextra, hb⟩ := hbound
    by_cases h : 1 < k 0
    · have h0 : 1 + ∏ i ∈ (range (k 0 + 1)).erase 1, Nat.nth (primeClass 0) i ≤ x := by
        have ht := hb 0 (by decide)
        rw [prod_range_one, ite_eq_left (And.intro rfl h), Icc_eq_empty_of_lt (by decide),
          prod_empty, pow_one] at ht
        exact ht
      have hs : ({0, 2} : Finset ℕ) ⊆ (range (k 0 + 1)).erase 1 := by
        simp only [subset_iff, mem_insert, mem_singleton, mem_erase, mem_range]
        omega
      have hl : ∏ i ∈ ({0, 2} : Finset ℕ), Nat.nth (primeClass 0) i ≤
          ∏ i ∈ (range (k 0 + 1)).erase 1, Nat.nth (primeClass 0) i := by
        refine prod_le_prod_of_subset_of_one_le hs fun i hi _ => ?_
        have hi' := mem_range.mp (mem_of_mem_erase hi)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hi | rfl
        · exact hpos 0 (by decide) i hi
        · exact hextra
      simp [h2, h5] at hl
      omega
    · have h1 : 1 + R 0 (k 0) * R 1 (k 1) ≤ x ^ 3 := by
        have ht := hb 1 le_rfl
        rw [prod_range_succ, prod_range_one, ite_eq_right (fun h' => h h'.2),
          ite_eq_right (fun h' => one_ne_zero h'.1), Icc_self, prod_singleton] at ht
        exact ht
      have hl := lower 1 3 le_rfl (by omega)
      have he : R 1 3 = 1729 := by simp [R, prod_range_succ, h7, h13, h19]
      have hp : 1 ≤ R 0 (k 0) := prod_pos fun i hi => hpos 0 (by decide) i (mem_range.mp hi)
      have hm := Nat.mul_le_mul_right (R 1 (k 1)) hp
      by_contra! hx'
      have hc : x ^ 3 ≤ 10 ^ 3 := Nat.pow_le_pow_left (by omega) _
      omega

end MathlibExtTest.NumberTheory.HybridPrimeDivisorBoundsRamifiedBoundPrimeDivisors
