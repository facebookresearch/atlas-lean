/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookGenFun

/-!
# Tests for fixed column hooks of prescribed size

Partitions with repeated parts give positive coefficients in the generating function for
positive, zero, and negative shifts. The examples use columns one and two and exercise hooks at
different rows.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 11 (`integers-2025-A28-thm-11`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookGenFun

open Finset PowerSeries MathlibExt MetaMathlibExt

private noncomputable def series (m k : ℕ) (h : ℤ) : ℚ⟦X⟧ :=
  ∑ l ∈ Icc 1 k,
    X ^ (((m : ℤ) - 1) * (2 * k - h - l) + k + l * (k - h - 1)).toNat *
      (qPochFin (X : ℚ⟦X⟧) ((k : ℤ) - h - 1).toNat * qPochFin X (m - 1))⁻¹ *
      gaussBinom X (k - 1) (l - 1)

private theorem positive_of_partition (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hh : h < k) (p : n.Partition)
    (hr : ((Icc 1 n).filter (fun r => IsFixedColumnHook p m r h ∧
      partitionHookLength p r m = k)).Nonempty) : 0 < coeff n (series m k h) := by
  rw [series, ← fixedColumnHook_hook_genFun n m k h hm hk hh]
  have hmem : p ∈ (Finset.univ : Finset n.Partition).filter (fun p =>
      ((Icc 1 n).filter (fun r => IsFixedColumnHook p m r h ∧
        partitionHookLength p r m = k)).Nonempty) := mem_filter.mpr ⟨mem_univ p, hr⟩
  exact_mod_cast card_pos.mpr ⟨p, hmem⟩

private def twoTwos : Nat.Partition 4 := ⟨{2, 2}, by decide, by decide⟩

-- In the first column the upper hook has positive shift and size three.
example : (Icc 1 4).filter (fun r => IsFixedColumnHook twoTwos 1 r 2 ∧
    partitionHookLength twoTwos r 1 = 3) = {1} := by decide

example : 0 < coeff 4 (series 1 3 2) := by
  apply positive_of_partition 4 1 3 2 (by decide) (by decide) (by decide) twoTwos
  exact ⟨1, by decide⟩

-- The upper hook in column two has positive shift and size two.
example : (Icc 1 4).filter (fun r => IsFixedColumnHook twoTwos 2 r 1 ∧
    partitionHookLength twoTwos r 2 = 2) = {1} := by decide

example : 0 < coeff 4 (series 2 2 1) := by
  apply positive_of_partition 4 2 2 1 (by decide) (by decide) (by decide) twoTwos
  exact ⟨1, by decide⟩

private def threeTwos : Nat.Partition 6 := ⟨{2, 2, 2}, by decide, by decide⟩

-- The middle hook has zero shift and size two.
example : (Icc 1 6).filter (fun r => IsFixedColumnHook threeTwos 2 r 0 ∧
    partitionHookLength threeTwos r 2 = 2) = {2} := by decide

example : 0 < coeff 6 (series 2 2 0) := by
  apply positive_of_partition 6 2 2 0 (by decide) (by decide) (by decide) threeTwos
  exact ⟨2, by decide⟩

-- The lower hook of the first repeated-part example has negative shift and size one.
example : (Icc 1 4).filter (fun r => IsFixedColumnHook twoTwos 2 r (-1) ∧
    partitionHookLength twoTwos r 2 = 1) = {2} := by decide

example : 0 < coeff 4 (series 2 1 (-1)) := by
  apply positive_of_partition 4 2 1 (-1) (by decide) (by decide) (by decide) twoTwos
  exact ⟨2, by decide⟩

end MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookGenFun
