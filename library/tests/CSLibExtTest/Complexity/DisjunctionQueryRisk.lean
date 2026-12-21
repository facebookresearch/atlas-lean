/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DisjunctionQueryRisk
import Mathlib.Tactic.NormNum

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open StatMech StatMech.OSSS

example : ∃ T : DecisionTree (Fin 2), (∀ x, (T.queried x).card ≤ 0) ∧
    expect (bernoulliWeight (1/2)) (fun x => if T.eval x ≠ decide (∃ i, x i = true)
      then (1:ℝ) else 0) = 1/4 := by
  have e := (disjunction_query_risk (n := 2) (d := 0) (by decide) (1/2)
    (by constructor <;> norm_num)).2
  norm_num at e ⊢; exact e
