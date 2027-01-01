/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteCramerLongGapCounts

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Finset

example (i : Fin 4) :
    let p (i : ℕ) : ℚ := if Odd i then 1 / 3 else 1 / 2
    let gapCount (s : Finset ℕ) :=
      ((range 7).filter fun i ↦ (i = 0 ∨ i ∈ s) ∧ Disjoint s (Ioc i (i + 2))).card
    (∑ s ∈ (Icc 1 8).powerset with gapCount s = i.val,
      (∏ j ∈ s, p j) * ∏ j ∈ Icc 1 8 \ s, (1 - p j)) =
      (![41, 190, 91, 2] : Fin 4 → ℚ) i / 324 := by
  fin_cases i <;> decide +kernel

#check MetaMathlibExt.finite_cramer_long_gap_polynomial
