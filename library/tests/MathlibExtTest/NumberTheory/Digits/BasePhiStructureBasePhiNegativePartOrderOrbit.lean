/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartOrderOrbit

/-!
# Tests for the orbit of the codes of the negative parts
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartOrderOrbit

open MetaMathlibExt

-- For `n = 1`: on `Ξ_1 = [2, 4]` every code is `0`, and the orbit modulo `F_2 = 1` is `[0]`.
example (c : ℕ → ℕ) (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2).toNat) :
    ([2, 3, 4].map c).destutter (· ≠ ·) = [0] := by
  have h := basePhi_negative_part_order_orbit 1 le_rfl c
    (fun N S hS => (hc N S hS).trans (by norm_num))
  have e1 : List.range' (lucasNumber (2 * 1 - 1) + 1) (lucasNumber (2 * 1)) = [2, 3, 4] := by
    decide
  have e2 : (List.range (Nat.fib (2 * 1))).map
      (fun j => (Nat.fib (2 * 1) - 1 + j * Nat.fib (2 * 1 - 2)) % Nat.fib (2 * 1)) = [0] := by
    decide
  rw [e1, e2] at h
  exact h

-- For `n = 2`: on `Ξ_2 = [5, 11]` the merged codes are `2, 0, 1`, the orbit of `F_4 - 1 = 2`
-- under addition of `F_2 = 1` modulo `F_4 = 3`.
example (c : ℕ → ℕ) (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 4).toNat) :
    ([5, 6, 7, 8, 9, 10, 11].map c).destutter (· ≠ ·) = [2, 0, 1] := by
  have h := basePhi_negative_part_order_orbit 2 (by norm_num) c
    (fun N S hS => (hc N S hS).trans (by norm_num))
  have e1 : List.range' (lucasNumber (2 * 2 - 1) + 1) (lucasNumber (2 * 2)) =
      [5, 6, 7, 8, 9, 10, 11] := by
    decide
  have e2 : (List.range (Nat.fib (2 * 2))).map
      (fun j => (Nat.fib (2 * 2) - 1 + j * Nat.fib (2 * 2 - 2)) % Nat.fib (2 * 2)) =
      [2, 0, 1] := by
    decide
  rw [e1, e2] at h
  exact h

-- For `n = 3`: on `Ξ_3 = [12, 29]` the merged codes are `7, 2, 5, 0, 3, 6, 1, 4`, the orbit of
-- `F_6 - 1 = 7` under addition of `F_4 = 3` modulo `F_6 = 8`.
example (c : ℕ → ℕ) (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 6).toNat) :
    ((List.range' 12 18).map c).destutter (· ≠ ·) = [7, 2, 5, 0, 3, 6, 1, 4] := by
  have h := basePhi_negative_part_order_orbit 3 (by norm_num) c
    (fun N S hS => (hc N S hS).trans (by norm_num))
  have e1 : List.range' (lucasNumber (2 * 3 - 1) + 1) (lucasNumber (2 * 3)) =
      List.range' 12 18 := by
    decide
  have e2 : (List.range (Nat.fib (2 * 3))).map
      (fun j => (Nat.fib (2 * 3) - 1 + j * Nat.fib (2 * 3 - 2)) % Nat.fib (2 * 3)) =
      [7, 2, 5, 0, 3, 6, 1, 4] := by
    decide
  rw [e1, e2] at h
  exact h

-- For every `n ≥ 1` the number of merged runs of codes on `Ξ_n` is `F_{2n}`.
example (n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℕ) (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * n).toNat) :
    (((List.range' (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n))).map c).destutter
      (· ≠ ·)).length = Nat.fib (2 * n) := by
  rw [basePhi_negative_part_order_orbit n hn c hc, List.length_map, List.length_range]

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartOrderOrbit
