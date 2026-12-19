/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectNcard

/-!
# Tests for the number of Type-A double-perfect partitions

The count gives $d_r(17)$ for $r = 1, \dots, 7$, Munagi's Example 3: $6, 3, 3, 1, 5, 1, 3$,
covering the three cases of the formula. For $r = 2$ the factorizations $3 \cdot 2$ and $6$ of
$6$ give the same Type-A partition of $8$; for $r = 3$ the factorization $2 \cdot 2 \cdot 2$ of $8$
gives none, as its perfect partition $(1, 2, 4)$ already has the part $4$; and $3$ and $4$ are parts
of MacMahon's partitions exactly as the lemma on prefixes says.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 3, display (18), its proof, and Example 3.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectNcard

open MetaMathlibExt

-- `r = 1`, `N = 17 ≡ 1 (mod 4)`: `f(16) - f(4) - (f(2) - 1) f(8) = 8 - 2 - 0 = 6`.
example : ({l | IsTypeADoublePerfect 1 17 l}.ncard : ℤ) = 6 := by
  rw [typeADoublePerfect_ncard 1 17 (by decide) (by decide)]
  decide

-- `r = 2`, `N = 17 ≡ -1 (mod 6)`: `f(15) - (f(3) - 1) f(5) = 3 - 0 = 3`.
example : ({l | IsTypeADoublePerfect 2 17 l}.ncard : ℤ) = 3 := by
  rw [typeADoublePerfect_ncard 2 17 (by decide) (by decide)]
  decide

-- `r = 3`, `N = 17`, neither case: `f(14) = 3`.
example : ({l | IsTypeADoublePerfect 3 17 l}.ncard : ℤ) = 3 := by
  rw [typeADoublePerfect_ncard 3 17 (by decide) (by decide)]
  decide

-- `r = 4`, `N = 17`, neither case: `f(13) = 1`.
example : ({l | IsTypeADoublePerfect 4 17 l}.ncard : ℤ) = 1 := by
  rw [typeADoublePerfect_ncard 4 17 (by decide) (by decide)]
  decide

-- `r = 5`, `N = 17 ≡ 5 (mod 12)`: `f(12) - f(1) - (f(6) - 1) f(2) = 8 - 1 - 2 = 5`.
example : ({l | IsTypeADoublePerfect 5 17 l}.ncard : ℤ) = 5 := by
  rw [typeADoublePerfect_ncard 5 17 (by decide) (by decide)]
  decide

-- `r = 6`, `N = 17`, neither case: `f(11) = 1`.
example : ({l | IsTypeADoublePerfect 6 17 l}.ncard : ℤ) = 1 := by
  rw [typeADoublePerfect_ncard 6 17 (by decide) (by decide)]
  decide

-- `r = 7`, `N = 17`, neither case: `f(10) = 3`.
example : ({l | IsTypeADoublePerfect 7 17 l}.ncard : ℤ) = 3 := by
  rw [typeADoublePerfect_ncard 7 17 (by decide) (by decide)]
  decide

-- For `r = 2`, the factorizations `3 · 2` and `6` of `6` give the same Type-A partition `(1^5, 3)`
-- of `8`: three parts `1` added to `(1^2, 3)`, and a part `3` added to `(1^5)`.
example : perfectPartitionOfFactorization [3, 2] + Multiset.replicate 3 1 =
    perfectPartitionOfFactorization [6] + {3} := by
  decide

-- For `r = 3` and `N = 11`, the factorization `2 · 2 · 2` of `8` gives no Type-A partition: its
-- perfect partition `(1, 2, 4)` has one part `1`, not three, and already has the part `4`, and
-- `(1, 2, 4^2)` is not double-perfect of order `3`.
example : perfectPartitionOfFactorization [2, 2, 2] = {1, 2, 4} ∧
    ¬ IsDoublePerfectOfOrder 3 11 {1, 2, 4, 4} := by
  refine ⟨by decide, ?_⟩
  unfold IsDoublePerfectOfOrder subpartitionCount
  decide

-- `4` is a part of MacMahon's partition of `2 · 2 · 3`, as the product of its prefix `2 · 2`, and
-- `3` is not, as no proper prefix has product `3`.
example : 4 ∈ perfectPartitionOfFactorization [2, 2, 3] ∧
    3 ∉ perfectPartitionOfFactorization [2, 2, 3] := by
  refine ⟨(mem_perfectPartitionOfFactorization_iff (by decide) (by decide)).mpr
    ⟨[2, 2], [3], rfl, by simp, rfl⟩, ?_⟩
  rw [mem_perfectPartitionOfFactorization_iff (by decide) (by decide)]
  rintro ⟨u, v, huv, hv, hu⟩
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · simp at hu
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
    obtain ⟨rfl, -⟩ := huv
    simp at hu
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
    obtain ⟨rfl, rfl, -⟩ := huv
    simp at hu
  · simp only [List.cons_append, List.cons.injEq] at huv
    obtain ⟨-, -, -, h⟩ := huv
    exact hv (List.append_eq_nil_iff.mp h.symm).2

end MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectNcard
