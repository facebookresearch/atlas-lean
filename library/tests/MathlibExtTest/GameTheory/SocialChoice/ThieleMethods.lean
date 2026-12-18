/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ThieleMethods
import Mathlib.Data.Fintype.Powerset

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

-- Two voters approve both 0 and 1; the third approves only 2.
private def ballots : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 1}, {2}]

private noncomputable abbrev election := thieleApprovalCommittee ballots 2 (by decide) (by decide)

-- Choosing both majority candidates wins under AV, but leaves one voter unrepresented.
example : {0, 1} ∈ election.1 (fun _ => 1) ∧
    {0, 1} ∉ election.1 (fun j => if j = 0 then 1 else 0) := by
  rw [election.2.2.1, election.2.2.2.1]
  simp only [Set.mem_ofPred_eq, IsAVCommittee]
  decide

-- PAV gives score 3 both to the majority pair and to a committee representing both groups.
example : {0, 1} ∈ election.1 (fun j => 1 / ((j + 1 : ℕ) : ℝ)) ∧
    {0, 2} ∈ election.1 (fun j => 1 / ((j + 1 : ℕ) : ℝ)) := by
  rw [election.2.2.2.2]
  simp only [Set.mem_ofPred_eq, IsPAVCommittee, pavScore, harmonic]
  decide +kernel
