/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RoundedWaitPrefixMinima
import Mathlib.Tactic

-- Enumerate the odd-tick counts directly. The six fine cells have bin totals
-- six, four and two; their counts are nonincreasing in the precise tick.
private def ok (a b c : ℕ) :=
  a≤6-a ∧ 4-b≤a ∧ b≤4-b ∧ 2-c≤b ∧ c≤2-c
private instance okDecidable (a b c : ℕ) : Decidable (ok a b c) := by unfold ok; infer_instance

example : ok 2 2 0 ∧ ok 3 1 1 ∧
    (∀ a : Fin 7,∀ b : Fin 5,∀ c : Fin 3,ok a b c →
      2≤a.val ∧ 4≤a.val+b.val ∧ 4≤a.val+b.val+c.val) ∧
    ¬∃ a : Fin 7,∃ b : Fin 5,∃ c : Fin 3,ok a b c ∧ a.val≤2 ∧ b.val≤1 := by decide
