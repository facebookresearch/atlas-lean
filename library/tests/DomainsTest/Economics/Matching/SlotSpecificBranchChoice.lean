/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.SlotSpecificBranchChoice
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Data.Fintype.Option

/-!
# Tests for slot-specific branch choice and the conditions on branch choice functions

A branch without slots chooses nothing. The two slot priorities of the examples exist: one gives a
choice function that is not unilaterally substitutable, the other one that does not satisfy the law
of aggregate demand, choosing two contracts from `{x₂, y}` and one from `{x₁, x₂, y}`. The
hypotheses of the examples are not vacuous restrictions: a slot priority that ranks the null
contract first does not rank `x₁` above it.
-/

namespace DomainsTest.Economics.Matching.SlotSpecificBranchChoice

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SlotSpecificPriorities
  Domains.Economics.Matching.BranchChoiceConditions
  Domains.Economics.Matching.SlotSpecificBranchChoice
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

-- A branch without slots chooses no contract.
example {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B)
    (slotPrio : ∀ (b : B), Fin 0 → StrictTotalOrder (Option { x : X // branch x = b }))
    (b : B) (Y : Finset X) :
    (branchChoiceFn agent branch (fun _ => 0) slotPrio b).choose Y = ∅ := by
  ext x
  simp [mem_branchChoice]

-- Two slot priorities exist whose choice functions fail unilateral substitutability and the law
-- of aggregate demand.
example : ∃ prio prio' : ∀ b : Unit, Fin (twoSlots b) →
      StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b }),
    ¬ IsUnilaterallySubstitutable exampleAgent
        (branchChoiceFn exampleAgent exampleBranch twoSlots prio ()) ∧
      ¬ SatisfiesLawOfAggregateDemand
        (branchChoiceFn exampleAgent exampleBranch twoSlots prio' ()) := by
  obtain ⟨prio, prio', -, -, h, h'⟩ :=
    exists_not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand
  exact ⟨prio, prio', h.2.2, h'.2.2⟩

-- The second slot priorities choose two contracts from `{x₂, y}` and one from all three.
example : ∃ prio' : ∀ b : Unit, Fin (twoSlots b) →
      StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b }),
    (branchChoice exampleAgent exampleBranch twoSlots prio' {1, 2} ()).card = 2 ∧
      (branchChoice exampleAgent exampleBranch twoSlots prio' {0, 1, 2} ()).card = 1 := by
  obtain ⟨-, prio', -, -, -, h₁, h₂, -⟩ :=
    exists_not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand
  exact ⟨prio', by rw [h₁]; decide, by rw [h₂]; decide⟩

-- A slot priority ranking the null contract first, then `x₁`, `x₂`, `y`.
private def nullFirst : Option { x : Fin 3 // exampleBranch x = () } → ℕ
  | none => 0
  | some m => m.val.val + 1

private theorem nullFirst_injective : Function.Injective nullFirst := by
  decide

-- It does not rank `x₁` above the null contract, so it fails the first slot's hypothesis.
example : ¬ RanksAboveNull (rankOrder nullFirst nullFirst_injective) [0] := by
  simp only [RanksAboveNull, rankOrder]
  decide

end DomainsTest.Economics.Matching.SlotSpecificBranchChoice
