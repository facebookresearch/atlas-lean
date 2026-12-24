/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NashFeasibleAboveDisagreementCompact
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

open MathlibExt.GameTheory.NashBargainingSolution Set

-- The box [0, 2] × [0, 3] with the disagreement point at its corner (0, 0); the pair (2, 3) is
-- strictly better for both players.
example : IsCompact {s ∈ Icc ((0 : ℝ), (0 : ℝ)) (2, 3) | (0 : ℝ) ≤ s.1 ∧ (0 : ℝ) ≤ s.2} :=
  isCompact_feasible_ge_disagreement (d := (0, 0)) isCompact_Icc
    (by rw [Icc_prod_eq]; exact (convex_Icc _ _).prod (convex_Icc _ _))
    (by norm_num [Prod.le_def]) ⟨(2, 3), by norm_num [Prod.le_def], by norm_num, by norm_num⟩

-- The same box with the disagreement point (1, 1) inside it.
example : IsCompact {s ∈ Icc ((0 : ℝ), (0 : ℝ)) (2, 3) | (1 : ℝ) ≤ s.1 ∧ (1 : ℝ) ≤ s.2} :=
  isCompact_feasible_ge_disagreement (d := (1, 1)) isCompact_Icc
    (by rw [Icc_prod_eq]; exact (convex_Icc _ _).prod (convex_Icc _ _))
    (by norm_num [Prod.le_def]) ⟨(2, 3), by norm_num [Prod.le_def], by norm_num, by norm_num⟩
