/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SalesRebookingCommission
import Mathlib.Tactic

open MathlibExt.GameTheory.SalesRebookingCommission

-- One sale per period and total pay 1 for two units: some ladder gains 1 by a single shift.
example : ∃ r : ℕ → ℝ, r 0 + r 1=1 ∧ r 0 + r 1 - 2 * r 0=1 := by
  obtain ⟨r, ⟨_, _, total⟩, gain⟩ := (safeguard 1 one_pos 1 (by norm_num)).2.1
  have one := gain 1 le_rfl
  norm_num [Finset.sum_range_succ] at total one
  exact ⟨r, total, one⟩
