/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic

/-! # Closest Search Bounds -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

-- Account for the number of support patterns using a simple power rather
-- than a factorial bound. One state is included even at radius zero.
lemma pattern_search_bound (d : ℕ) :
    (4 * d + 1) ^ (4 * d + 1) * (32 * d^2 + 1) ^ (4 * d) ≤
      (d + 2) ^ (44 * (d + 1)) := by
  let x := d + 2
  have hx : 2 ≤ x := by omega
  have hx2 : 4 ≤ x^2 := by
    simpa only [Nat.reducePow] using (Nat.pow_le_pow_left hx 2)
  have hx6 : 64 ≤ x^6 := by
    simpa only [Nat.reducePow] using (Nat.pow_le_pow_left hx 6)
  have hd : d ≤ x := by omega
  have hd2 := Nat.pow_le_pow_left hd 2
  have hs₁ : 4*d+1 ≤ x^3 := by
    calc
      4*d+1 ≤ 4*x := by omega
      _ ≤ x^2*x := Nat.mul_le_mul_right _ hx2
      _ = x^3 := by ring
  have hs₂ : 32*d^2+1 ≤ x^8 := by
    have hp : 1 ≤ x^2 := by omega
    calc
      32*d^2 + 1 ≤ 33*x^2 := by omega
      _ ≤ x^6 * x^2 := Nat.mul_le_mul_right _ (by omega)
      _ = x^8 := by ring
  change _ ≤ x ^ _
  calc
    _ ≤ (x^3) ^ (4*d+1) * (x^8) ^ (4*d) := Nat.mul_le_mul
      (Nat.pow_le_pow_left hs₁ _) (Nat.pow_le_pow_left hs₂ _)
    _ = x ^ (44*d+3) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma short_search_bound (d : ℕ) :
    (18 * d * (12*d+1)+1) ^ (2*d) ≤ (d+2) ^ (20 * (d+1)) := by
  let x := d+2
  have hx : 2 ≤ x := by omega
  have hlarge : 256 ≤ x^8 := by
    simpa only [Nat.reducePow] using Nat.pow_le_pow_left hx 8
  have hsq : 1 ≤ x^2 := by
    have h := Nat.pow_le_pow_left hx 2
    omega
  have hbase : 18*d*(12*d+1)+1 ≤ x^10 := by
    have hmul : d*(12*d+1) ≤ x*(12*x) := Nat.mul_le_mul (by omega) (by omega)
    have hm : 18*d*(12*d+1) ≤ 216*x^2 := by
      have h := Nat.mul_le_mul_left 18 hmul
      calc
        18*d*(12*d+1) = 18*(d*(12*d+1)) := by ring
        _ ≤ 18*(x*(12*x)) := h
        _ = 216*x^2 := by ring
    calc
      _ ≤ 217*x^2 := by omega
      _ ≤ x^8*x^2 := Nat.mul_le_mul_right _ (by omega)
      _ = x^10 := by ring
  change _ ≤ x ^ _
  calc
    _ ≤ (x^10) ^ (2*d) := Nat.pow_le_pow_left hbase _
    _ = x ^ (20*d) := by rw [← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
