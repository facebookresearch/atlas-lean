/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.ArrowUnanimity
import MathlibExt.GameTheory.SocialChoice.CondorcetCycle
import Mathlib.Tactic.FinCases

/-! # Identical ballots versus unanimous comparisons

Two voters submit `ABC` and `CAB`. They agree on `A` versus `B`, but not on the whole ballot.
A rule which defaults to `BCA` whenever ballots differ separates the two unanimity conditions.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.ArrowUnanimity

open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle

private noncomputable def consensusOrDefault : SocialWelfareFunction (Fin 3) (Fin 2) := by
  classical
  exact fun p => if p 0 = p 1 then p 0 else cycOrder 1

private theorem agreesOnConstants (r : StrictTotalOrder (Fin 3)) :
    consensusOrDefault (fun _ => r) = r := by simp [consensusOrDefault]

private def mixed : Profile (Fin 3) (Fin 2) := ![cycOrder 0, cycOrder 2]

private theorem mixed_not_identical : mixed 0 ≠ mixed 1 := by
  intro e
  have h : (mixed 0).lt 0 2 := by change crank 0 0 < crank 0 2; decide
  rw [e] at h
  exact (by decide : ¬ crank 2 0 < crank 2 2) h

private theorem notPareto : ¬ IsPareto consensusOrDefault := by
  intro h
  have hab := h mixed 0 1 (by
    intro i
    fin_cases i <;> first | exact (by decide : crank 0 0 < crank 0 1)
                          | exact (by decide : crank 2 0 < crank 2 1))
  have hdefault : consensusOrDefault mixed = cycOrder 1 := by
    simp [consensusOrDefault, mixed_not_identical]
  rw [hdefault] at hab
  exact (by decide : ¬ crank 1 0 < crank 1 1) hab

example : ¬ IsIIA consensusOrDefault := fun h =>
  notPareto ((isPareto_iff_unanimous_of_isIIA _ h).2 agreesOnConstants)

-- Projection to the second voter is a genuine witness of both formulations of dictatorship.
example : IsDictator (fun p : Profile (Fin 3) (Fin 2) => p 1) 1 :=
  (isDictator_iff_eq_ballot _ _).2 fun _ => rfl

end MathlibExtTest.GameTheory.SocialChoice.ArrowUnanimity
