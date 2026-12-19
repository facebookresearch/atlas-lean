/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumFreeThird
import Mathlib.Tactic.NormNum

open Finset MathlibExt.NumberTheory MetaMathlibExt

-- The set may mix positive and negative integers, including opposites.
example : ∃ B ⊆ ({-2, -1, 1, 2, 3, 4} : Finset ℤ),
    IsSumFreeSet (B : Set ℤ) ∧ 3 ≤ B.card := by
  let A : Finset ℤ := {-2, -1, 1, 2, 3, 4}
  have hc : A.card = 6 := by decide
  have hn : A.Nonempty := Finset.card_pos.mp (hc ▸ by decide)
  obtain ⟨B, hb, hf, h⟩ := exists_sumFree_subset_third A hn (by decide)
  exact ⟨B, hb, hf, by omega⟩

#print axioms exists_sumFree_subset_third
