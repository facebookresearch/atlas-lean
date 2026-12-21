/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartOrderRotation

/-!
# Tests for the golden rotation order of the negative-part codes
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartOrderRotation

open MetaMathlibExt

open scoped goldenRatio

-- Both conclusions for `n = 2`: the merged codes on `Ξ_2 = {5, …, 11}` form a permutation of
-- `0, 1, 2` along which `{(k+1)φ}` strictly decreases.
example (c : ℕ → ℕ) (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * 2).toNat) :
    (((List.range' (lucasNumber 3 + 1) (lucasNumber 4)).map c).destutter (· ≠ ·)).Perm
        (List.range 3) ∧
      (((List.range' (lucasNumber 3 + 1) (lucasNumber 4)).map c).destutter (· ≠ ·)).Pairwise
        (fun i j => Int.fract (((j : ℝ) + 1) * φ) < Int.fract (((i : ℝ) + 1) * φ)) :=
  basePhi_negative_part_order_rotation 2 (by norm_num) c hc

-- Corollary of the permutation part for `n = 3`: the merged list has `F_6 = 8` entries.
example (c : ℕ → ℕ) (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * 3).toNat) :
    (((List.range' (lucasNumber 5 + 1) (lucasNumber 6)).map c).destutter (· ≠ ·)).length = 8 := by
  have h := (basePhi_negative_part_order_rotation 3 (by norm_num) c hc).1.length_eq
  rw [h, List.length_range]
  decide

-- Corollary of both parts: the merged list has no repeated entries, and every code below
-- `F_{2n}` occurs in it, for every `n ≥ 1`.
example (n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℕ) (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * n).toNat) (k : ℕ)
    (hk : k < Nat.fib (2 * n)) :
    (((List.range' (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n))).map c).destutter
        (· ≠ ·)).Nodup ∧
      k ∈ ((List.range' (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n))).map c).destutter
        (· ≠ ·) := by
  obtain ⟨hp, -⟩ := basePhi_negative_part_order_rotation n hn c hc
  exact ⟨hp.nodup_iff.mpr List.nodup_range, hp.mem_iff.mpr (List.mem_range.mpr hk)⟩

-- Corollary of the order part: the first entry `k` of the merged list for `n = 2` has the
-- largest fractional part, so `{(k+1)φ} ≥ {2φ}` for the entry `1`.
example (c : ℕ → ℕ) (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * 2).toNat) (a b : ℕ) (l : List ℕ)
    (hl : ((List.range' (lucasNumber 3 + 1) (lucasNumber 4)).map c).destutter (· ≠ ·) =
      a :: b :: l) :
    Int.fract (((b : ℝ) + 1) * φ) < Int.fract (((a : ℝ) + 1) * φ) := by
  have h := (basePhi_negative_part_order_rotation 2 (by norm_num) c hc).2
  rw [hl, bind_pure_comp, List.map_eq_map, List.pairwise_map] at h
  exact List.rel_of_pairwise_cons h (by simp)

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartOrderRotation
