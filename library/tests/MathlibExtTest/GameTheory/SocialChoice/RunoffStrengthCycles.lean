/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RunoffStrengthCycles

namespace MathlibExtTest.GameTheory.SocialChoice.RunoffStrengthCycles

open MathlibExt.GameTheory MathlibExt.GameTheory.SocialChoice.RunoffStrengthCycles Finset

-- Recheck the *printed* cycle proportions, not the corrected example. At scale 20 the
-- original profile has eight ABC, seven BCA and five CAB ballots. Both winners are A.
private def printedRest :=
  List.replicate 3 (Equiv.refl (Fin 3)) ++ List.replicate 2 (Equiv.addRight (2 : Fin 3))
private def printedFull := addBlocks printedRest 5

example : (tally printedFull univ 0, tally printedFull univ 1, tally printedFull univ 2) =
    (8, 7, 5) ∧
    (tally printedFull {0, 1} 0, tally printedFull {0, 1} 1) = (13, 7) ∧
    (tally printedRest {0, 1} 0, tally printedRest {0, 1} 1) = (3, 2) ∧
    valid true printedFull univ [2, 1, 0] ∧ valid true printedRest univ [2, 1, 0] := by decide

-- At the exact threshold with three candidates, the last two tie. Both legal orders survive,
-- but neither is strictly forced. Thus a one-vote margin shift cannot be called a strict flip.
example : let P := List.replicate 2 (Equiv.refl (Fin 3)) ++
      List.replicate 3 (Equiv.addRight (2 : Fin 3))
    let Q := addBlocks P 1
    valid true P univ [2, 0, 1] ∧ valid false Q univ [2, 0, 1] ∧ valid false Q univ [2, 1, 0] ∧
      valid true Q univ [2, 0, 1] = false ∧ valid true Q univ [2, 1, 0] = false := by decide

-- Under the public rule the same tied final leaves both finalists as possible winners.
example : let P := List.replicate 2 (Equiv.refl (Fin 3)) ++
      List.replicate 3 (Equiv.addRight (2 : Fin 3))
    let Q := addBlocks P 1
    SocialChoice.InstantRunoff.Wins (ballots Q) univ 0 ∧
      SocialChoice.InstantRunoff.Wins (ballots Q) univ 1 := by
  intro _ _
  exact ⟨(wins_iff_valid _ _ _).mpr ⟨[2, 1], by decide⟩,
    (wins_iff_valid _ _ _).mpr ⟨[2, 0], by decide⟩⟩

-- Check explicitly that a single block consists of four different rotations. Check the two
-- intermediate tallies in the four-candidate election with this one block added.
example : let P := List.replicate 3 (Equiv.addRight (2 : Fin 4)) ++
      List.replicate 3 (Equiv.addRight (1 : Fin 4)) ++ [Equiv.swap (1 : Fin 4) 3]
    let Q := addBlocks P 1
    (cycle 4).map (fun r => r 0) = [0, 1, 2, 3] ∧
    (tally Q univ 0, tally Q univ 1, tally Q univ 2, tally Q univ 3) = (2, 1, 4, 4) ∧
    (tally Q {0, 2, 3} 0, tally Q {0, 2, 3} 2, tally Q {0, 2, 3} 3) = (2, 5, 4) := by decide

end MathlibExtTest.GameTheory.SocialChoice.RunoffStrengthCycles
