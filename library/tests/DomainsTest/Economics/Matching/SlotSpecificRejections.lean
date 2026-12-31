/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.SlotSpecificRejections
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Data.Fintype.Option

/-!
# Rejection tests for slot-specific branch choice

An offer for another branch cannot change the chosen set. In the one-slot example,
contracts 0 and 2 name the same agent. Contract 2 loses to 1 and remains rejected
when 0 wins. The final example separates bilateral from unilateral substitutability.
-/

namespace DomainsTest.Economics.Matching.SlotSpecificRejections

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SlotSpecificPriorities
  Domains.Economics.Matching.BranchChoiceConditions
  Domains.Economics.Matching.SlotSpecificBranchChoice
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

-- There is no freshness restriction on the agent of the outside offer.
example {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (b : B) (Y : Finset X) (z : X) (hz : branch z ≠ b) :
    (branchChoiceFn agent branch q slotPrio b).choose Y =
      (branchChoiceFn agent branch q slotPrio b).choose (insert z Y) := by
  apply (isBilaterallySubstitutable_and_satisfiesIRC agent branch q slotPrio b).2
    z (mem_univ _) Y (subset_univ _)
  intro h
  exact hz ((branchChoiceFn agent branch q slotPrio b).choose_branch _ (subset_univ _) z h)

-- Rank 0 above 1 above 2 above the null option. Only contract 1 names the second agent.
example :
    ∃ prio : ∀ b : Unit, Fin 1 → StrictTotalOrder (Option { _x : Fin 3 // () = b }),
      let C := branchChoiceFn (fun x : Fin 3 => decide (x = 1)) (fun _ => ()) (fun _ => 1) prio ()
      C.choose {1} = C.choose {2, 1} ∧ 2 ∉ C.choose {2, 1} ∧
        2 ∉ C.choose {2, 0, 1} ∧ 0 ∈ C.choose {2, 0, 1} := by
  let prio : ∀ b : Unit, Fin 1 → StrictTotalOrder (Option { _x : Fin 3 // () = b }) :=
    fun b _ => rankOrder (fun m : Option { _x : Fin 3 // () = b } =>
      match m with
      | none => 3
      | some z => z.val.val) (by cases b; decide)
  refine ⟨prio, ?_⟩
  intro C
  have h := isBilaterallySubstitutable_and_satisfiesIRC
    (fun x : Fin 3 => decide (x = 1)) (fun _ => ()) (fun _ => 1) prio ()
  have h₁ : slotAssignment (fun x : Fin 3 => decide (x = 1)) (fun _ => ()) (fun _ => 1)
      prio {2, 1} () = fun _ => some ⟨1, rfl⟩ := by
    symm
    refine eq_slotAssignment (agent := fun x : Fin 3 => decide (x = 1))
      (branch := fun _ : Fin 3 => ()) (q := fun _ : Unit => 1) (slotPrio := prio)
      (Y := {2, 1}) (b := ()) (taken := fun _ => some ⟨1, rfl⟩) ?_
    simp only [IsSlotChoice, prio, rankOrder]
    decide
  have h₀ : slotAssignment (fun x : Fin 3 => decide (x = 1)) (fun _ => ()) (fun _ => 1)
      prio {2, 0, 1} () = fun _ => some ⟨0, rfl⟩ := by
    symm
    refine eq_slotAssignment (agent := fun x : Fin 3 => decide (x = 1))
      (branch := fun _ : Fin 3 => ()) (q := fun _ : Unit => 1) (slotPrio := prio)
      (Y := {2, 0, 1}) (b := ()) (taken := fun _ => some ⟨0, rfl⟩) ?_
    simp only [IsSlotChoice, prio, rankOrder]
    decide
  have hr : 2 ∉ C.choose {2, 1} := by
    unfold C
    rw [branchChoiceFn_choose, mem_branchChoice, h₁]
    decide
  refine ⟨h.2 2 (mem_univ _) {1} (subset_univ _) hr, hr,
    h.1 2 (mem_univ _) 0 (mem_univ _) {1} (subset_univ _) (by decide) (by decide) hr, ?_⟩
  unfold C
  rw [branchChoiceFn_choose, mem_branchChoice, h₀]
  exact ⟨0, rfl⟩

-- Both guarantees coexist with the library's two-slot counterexample to the stronger rule.
example : ∃ prio : ∀ b : Unit, Fin (twoSlots b) →
      StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b }),
    IsBilaterallySubstitutable exampleAgent
        (branchChoiceFn exampleAgent exampleBranch twoSlots prio ()) ∧
      SatisfiesIRC (branchChoiceFn exampleAgent exampleBranch twoSlots prio ()) ∧
      ¬ IsUnilaterallySubstitutable exampleAgent
        (branchChoiceFn exampleAgent exampleBranch twoSlots prio ()) := by
  obtain ⟨prio, -, -, -, failure, -⟩ :=
    exists_not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand
  have h := isBilaterallySubstitutable_and_satisfiesIRC exampleAgent exampleBranch twoSlots prio ()
  exact ⟨prio, h.1, h.2, failure.2.2⟩

end DomainsTest.Economics.Matching.SlotSpecificRejections
