/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import all MathlibExt.NumberTheory.MonochromaticUnitFractionsErdosProblem46

/-! # Tests for monochromatic unit fraction sums (Erdős Problem 46) -/

open MathlibExt.NumberTheory.MonochromaticUnitFractionsErdosProblem46Wanted

-- Colour by residue modulo `r`: the denominators may all be taken in one residue class.
example (r : ℕ) (hr : 0 < r) :
    ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧
      (∃ i < r, ∀ n ∈ S, n % r = i) ∧ ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  obtain ⟨S, hS, ⟨i, hi⟩, hsum⟩ :=
    colouringUnitFractionSum_holds r (fun n => ⟨n % r, Nat.mod_lt _ hr⟩)
  exact ⟨S, hS, ⟨i.val, i.isLt, fun n hn => congrArg Fin.val (hi n hn)⟩, hsum⟩

-- For colouring by parity, `2, 4, 6, 12` are distinct even integers with
-- `1/2 + 1/4 + 1/6 + 1/12 = 1`.
example :
    let c : ℕ → Fin 2 := fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩
    ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧
      (∃ i : Fin 2, ∀ n ∈ S, c n = i) ∧ ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  refine ⟨{2, 4, 6, 12}, by decide, ⟨0, by decide⟩, ?_⟩
  norm_num

#print axioms colouringUnitFractionSum_holds
