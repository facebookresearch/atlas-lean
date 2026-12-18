/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksCardZeroFixedColumnHookEqTwoColorCount

/-!
# Tests for zero-fixed hooks in column `m` and two-colored partitions

The tests cover the empty partition, columns beyond every part, the first column, and a case
where the second color of the small parts occurs.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 1 (`integers-2025-A28-thm-1`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksCardZeroFixedColumnHookEqTwoColorCount

open MetaMathlibExt

/-- The partitions of `n` with a `0`-fixed hook in column `m`. -/
private def hooked (n m : ℕ) : Finset n.Partition :=
  (Finset.univ : Finset n.Partition).filter
    (fun p => ((Finset.Icc 1 n).filter (fun s => IsFixedColumnHook p m s 0)).Nonempty)

/-- The triples `(μ, ν, L)` counted by the theorem. -/
private def twoColorCount (n m : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n + 1), ∑ μ : a.Partition,
    ∑ _ν ∈ (Finset.univ : Finset (n - a).Partition).filter (fun ν => ∀ x ∈ ν.parts, x ≤ m - 1),
      (μ.parts.toFinset.filter (fun L => μ.parts.count L = L + m - 1 ∧
        Disjoint (Finset.Icc (L + 1) (L + 2 * m - 2)) μ.parts.toFinset)).card

private theorem card_hooked (n m : ℕ) (hm : 1 ≤ m) : (hooked n m).card = twoColorCount n m :=
  card_zeroFixedColumnHook_eq_twoColor_count n m hm

-- `n = 0`: the empty partition has no row, so no triple exists in any column.
example (m : ℕ) (hm : 1 ≤ m) : twoColorCount 0 m = 0 := by
  rw [← card_hooked 0 m hm, hooked]
  simp

-- `m > n`: no row reaches column `m`, so no part `L` occurs `L + m - 1` times either.
example (n m : ℕ) (hnm : n < m) : twoColorCount n m = 0 := by
  rw [← card_hooked n m (by omega), Finset.card_eq_zero, hooked, Finset.filter_eq_empty_iff]
  rintro p - ⟨s, hs⟩
  have hrow : partitionRowLen p s ≤ n := by
    simpa [partitionRowLen] using
      Finset.card_le_card (Finset.filter_subset (fun j => s ≤ partitionColLen p j) (Finset.Icc 1 n))
  have := ((Finset.mem_filter.mp hs).2).2.2.1
  omega

/-- The partition `(1, 1, 1)` of `3`. -/
private def ones3 : Nat.Partition 3 := ⟨{1, 1, 1}, by decide, by decide⟩

-- `m = 1`: `(1, 1, 1)` has the hook length `2` at row `2` of the first column, and the triple
-- `μ = (2, 1)`, `ν = ∅`, `L = 1` satisfies the conditions with an empty gap.
example : IsFixedColumnHook ones3 1 2 0 := by decide

example : 1 ≤ twoColorCount 3 1 := by
  rw [← card_hooked 3 1 le_rfl, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
  refine Finset.ne_empty_of_mem (a := ones3) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 2, ?_⟩)
  decide

example : ({2, 1} : Multiset ℕ).count 1 = 1 + 1 - 1 ∧
    Disjoint (Finset.Icc (1 + 1) (1 + 2 * 1 - 2)) ({2, 1} : Multiset ℕ).toFinset := by
  decide

/-- The partition `(2, 1)` of `3`. -/
private def twoOne : Nat.Partition 3 := ⟨{2, 1}, by decide, by decide⟩

-- `m = 2`: `(2, 1)` has the hook length `1` at row `1` of column `2`; its triple is
-- `μ = (1, 1)`, `ν = (1)`, `L = 1`, whose second color is nonempty.
example : IsFixedColumnHook twoOne 2 1 0 := by decide

example : 1 ≤ twoColorCount 3 2 := by
  rw [← card_hooked 3 2 (by decide), Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
  refine Finset.ne_empty_of_mem (a := twoOne) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, ?_⟩)
  decide

example : ({1, 1} : Multiset ℕ).count 1 = 1 + 2 - 1 ∧
    Disjoint (Finset.Icc (1 + 1) (1 + 2 * 2 - 2)) ({1, 1} : Multiset ℕ).toFinset := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksCardZeroFixedColumnHookEqTwoColorCount
