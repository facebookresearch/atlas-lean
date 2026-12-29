/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SquareWalkSideInformation

open InformationTheory Finset

-- With four observed steps there are 64 possible paths; any decoder receiving no
-- message can recover at most 32, whatever it predicts for each horizontal record.
example (g : (Fin 5 → Bool) → Fin 5 → Bool) :
    let fiber := fun x : Fin 5 → Bool => univ.filter fun y : Fin 5 → Bool => ∀ i : Fin 4,
      (x i.succ = x i.castSucc ↔ y i.succ ≠ y i.castSucc)
    (∑ x, (fiber x).card) = 64 ∧ (∑ x, ((fiber x).filter (· = g x)).card) ≤ 32 := by
  intro fiber
  have h := square_walk_side_information 4
  exact ⟨h.2.2.1,h.2.2.2.2 ⟨g,rfl⟩⟩
