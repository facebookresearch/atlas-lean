/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtendedFormula
import Mathlib.Tactic.NormNum

/-!
# Tests for the enumeration of saturated extended 2-regular simple stacks
-/

namespace DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtendedFormula

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
open WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

/-- The count of saturated extended stacks is the count of the class `ESatC` on `[1, n + 1)`,
for every `n` and `k`. -/
example (n k : ℕ) : extendedSaturatedCount n k = cnt ESatC 1 (n + 1) k :=
  extendedSaturatedCount_eq_cnt n k

/-- On `[6]` with `3` arcs the formula gives the number of saturated extended stacks. -/
example : (extendedSaturatedCount 6 3 : ℚ) = extendedFormula 6 3 :=
  extendedSaturatedCount_eq_extendedFormula 6 3 (by norm_num) (by norm_num)

/-- The formula also describes larger vertex sets. -/
example : (extendedSaturatedCount 12 5 : ℚ) = extendedFormula 12 5 :=
  extendedSaturatedCount_eq_extendedFormula 12 5 (by norm_num) (by norm_num)

/-- On an interval of length at least `6`, wrapping an internally saturated stack without visible
vertices (the class `IsN`) in one arc gives a saturated extended stack. The other direction fails on
three vertices: the single spanning arc is saturated, but the vertex under it is visible inside. -/
example (a b : ℕ) (hab : a + 6 ≤ b) (D : Finset (ℕ × ℕ)) (h : FamA4 a b D) : ESatC a b D :=
  famA4_esatC hab h

/-- The formula itself, independently of the count: $ELO(6, 3) = 3$, as in Table 3 of Guo, Jin,
Sun and Weng. -/
theorem extendedFormula_six_three : extendedFormula 6 3 = 3 := by
  rw [extendedFormula, show Finset.Icc 1 (3 + 1) = {1, 2, 3, 4} by decide]
  simp [extendedP1, extendedP2, extendedP3, extendedP4, intChoose, Nat.descFactorial,
    Nat.choose]
  norm_num

/-- $ELO(12, 5) = 444$, as in Table 3 of Guo, Jin, Sun and Weng. -/
example : extendedFormula 12 5 = 444 := by
  rw [extendedFormula, show Finset.Icc 1 (5 + 1) = {1, 2, 3, 4, 5, 6} by decide]
  simp [extendedP1, extendedP2, extendedP3, extendedP4, intChoose, Nat.descFactorial,
    Nat.choose]
  norm_num

/-- With the theorem, there are three saturated extended stacks on $[6]$ with three arcs. -/
example : extendedSaturatedCount 6 3 = 3 := by
  have h := extendedSaturatedCount_eq_extendedFormula 6 3 (by norm_num) (by norm_num)
  rw [extendedFormula_six_three] at h
  exact_mod_cast h

end DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtendedFormula
