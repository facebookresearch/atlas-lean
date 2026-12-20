/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DotsBoxesControlledValue
import Mathlib.Tactic

/-! # Controlled margins, including taking back control -/

open Multiset MathlibExt.GameTheory.DotsBoxesControlledValue
open MathlibExt.GameTheory.DotsBoxesControlledValue.Component

-- Two three-chains and one ten-loop. Opening a chain first yields the minimum of six.
-- Opening the loop first can instead give ten: the earlier opener takes the next whole chain,
-- so the original controller is back in control for the last component.
example :
    let g := loop 3 ::ₘ three ::ₘ three ::ₘ 0
    IsLeast {z | Margin true g z} 6 ∧ Margin true g 10 := by
  dsimp only
  constructor
  · exact (show controlled (loop 3 ::ₘ three ::ₘ three ::ₘ 0) = 6 by decide) ▸ controlled_value _
  · have last : Margin true (three ::ₘ 0) 3 :=
      .surrender (by unfold Keeps; decide) (.done false)
    have regains : Margin false (three ::ₘ three ::ₘ 0) 0 := .oppTake (by simp) last
    exact .surrender (by unfold Keeps; decide) regains

-- After one chain is opened, the ten-loop can be taken against a lone three-chain. The
-- opponent now sweeps the three boxes, making the two margins 7 and 6 in succession.
example : Margin true (three ::ₘ loop 3 ::ₘ three ::ₘ 0) 6 := by
  have ends : Margin false (three ::ₘ 0) (-3) := .oppTake (by simp) (.done true)
  have sw : Margin true (loop 3 ::ₘ three ::ₘ 0) 7 := .surrender (by unfold Keeps; decide) ends
  exact .retain (by unfold Keeps; decide) sw

-- A remaining four-chain prevents the exceptional surrender on opening a loop. In contrast,
-- even many three-chains do not prevent it.
example (n : ℕ) : Keeps (loop n) (three ::ₘ chain 0 ::ₘ 0) ∧
    ¬ Keeps (loop n) (replicate (n + 1) three) := by simp [keeps_iff, mem_replicate]

-- A committed controller really can lose, by an arbitrarily large margin, even though only
-- legal long chains are present.
example (n : ℕ) : IsLeast {z | Margin true (replicate (n + 5) three) z} (-(n : ℤ) - 1) := by
  have h : controlled (replicate (n + 5) three) = -(n : ℤ) - 1 := by
    simp [controlled, terminalBonus, num, tag, boxes, count_replicate]; omega
  rw [← h]; exact controlled_value _
