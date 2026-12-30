/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsHalvedPerfectIsDoublePerfectNotTypeA
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsTypeBDoublePerfectNcard

/-!
# Tests for the count of Type-B double-perfect partitions

The three cases of the count, for small orders. For $r = 1$ the constant $f(4) - 1 - f(2)$ is $0$,
so every double-perfect partition of order $1$ and total at least $7$ is of Type A. For $r = 2$ the
constant is $f(6) - 1 - f(3) = 1$. Among the totals $N \ge 3r + 4 = 10$, which the theorem covers,
the smallest with a Type-B partition is $11$, where the only one is $(1, 2^2, 3^2)$.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsTypeBDoublePerfectNcard

open MetaMathlibExt

-- `11 ≡ -1 (mod 6)`: the count is `(f(6) - 1 - f(3)) f(3) = 1`. The only Type-B double-perfect
-- partition of `11` of order `2` is `(1, 2^2, 3^2)`, from the factorizations `2 · 3` of `6` and
-- `3` of `3`.
example : {l | IsDoublePerfectOfOrder 2 11 l ∧ ¬ IsTypeADoublePerfect 2 11 l} =
    {{1, 2, 2, 3, 3}} := by
  have hone : ({l | IsDoublePerfectOfOrder 2 11 l ∧ ¬ IsTypeADoublePerfect 2 11 l}.ncard : ℤ) =
      1 := by
    rw [typeBDoublePerfect_ncard 2 11 (by decide) (by decide)]
    decide
  obtain ⟨l, hl⟩ := Set.ncard_eq_one.mp (by exact_mod_cast hone)
  have hmem := halvedPerfect_isDoublePerfect_not_typeA 2 11 (by decide) [2, 3] [3] (by simp)
    (by simp) (by simp) (by simp) (by decide) (by decide) (by simp) (by simp)
  have e : perfectPartitionOfFactorization [2, 3] +
      (perfectPartitionOfFactorization [3]).map ((2 + 1) * ·) = {1, 2, 2, 3, 3} := by
    decide
  rw [e] at hmem
  have h : ({1, 2, 2, 3, 3} : Multiset ℕ) ∈ ({l} : Set (Multiset ℕ)) := hl ▸ hmem
  rw [hl, Set.mem_singleton_iff.mp h]

-- `20 ≡ 2 (mod 6)`: the count is `(f(6) - 1 - f(3)) (f(6) - f(3)) = 3 - 1 = 2`.
example : ({l | IsDoublePerfectOfOrder 2 20 l ∧ ¬ IsTypeADoublePerfect 2 20 l}.ncard : ℤ) = 2 := by
  rw [typeBDoublePerfect_ncard 2 20 (by decide) (by decide)]
  decide

-- `23 ≡ -1 (mod 12)`: the count is `(f(12) - 1 - f(6)) f(3) = 8 - 1 - 3 = 4`.
example : ({l | IsDoublePerfectOfOrder 5 23 l ∧ ¬ IsTypeADoublePerfect 5 23 l}.ncard : ℤ) = 4 := by
  rw [typeBDoublePerfect_ncard 5 23 (by decide) (by decide)]
  decide

-- `12 ≡ 0 (mod 6)`: there are none.
example : ({l | IsDoublePerfectOfOrder 2 12 l ∧ ¬ IsTypeADoublePerfect 2 12 l}.ncard : ℤ) = 0 := by
  rw [typeBDoublePerfect_ncard 2 12 (by decide) (by decide)]
  decide

-- For `r = 1` there are none for any total `N ≥ 3 * 1 + 4 = 7`, the range of the theorem.
example (N : ℕ) (hN : 7 ≤ N) :
    ({l | IsDoublePerfectOfOrder 1 N l ∧ ¬ IsTypeADoublePerfect 1 N l}.ncard : ℤ) = 0 := by
  have hc : (orderedFactorizationCount (2 * (1 + 1)) : ℤ) - 1 -
      orderedFactorizationCount (1 + 1) = 0 := by decide
  rw [typeBDoublePerfect_ncard 1 N le_rfl (by omega), hc]
  simp

end MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsTypeBDoublePerfectNcard
