/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdderWeightSideInformation
import Mathlib.Tactic

open Finset InformationTheory

-- The four mixed positions and first sender's total weight three leave six possibilities.
-- Five helper labels are insufficient and six suffice, on exactly this observed fiber.
example : let D : Finset (Fin 5) := {4}
    let M : Finset (Fin 5) := {0,1,2,3}
    let F := (univ : Finset (Finset (Fin 5) × Finset (Fin 5))).filter fun z =>
      z.1 ∩ z.2=D ∧ z.1 ∪ z.2=D ∪ M ∧ z.1.card=D.card+2
    ¬Nonempty (↥F ↪ Fin 5) ∧ Nonempty (↥F ↪ Fin 6) := by
  intro D M F
  have h := (adder_weight_side_information D M (by decide) 2).2.2
  exact ⟨fun e => (by decide : ¬M.card.choose 2 ≤ 5) ((h 5).mp e),(h 6).mpr (by decide)⟩
