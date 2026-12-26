/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Matching.BranchChoiceConditions
public import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.SlotAssignment
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# Airline upgrades with slot-specific priorities

Contracts `0`, `1`, `2` are a cash upgrade for `i`, a miles upgrade for `i` and a miles upgrade
for `j`. We identify the customers by their frequent-flyer status: `true` for `i` (higher) and
`false` for `j` (lower). Both slots belong to the single business-class branch.

## References

* [S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*
  (Section 4, Example 5)][kominers2016matching] (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.Matching.AirlineUpgrade

open Finset BranchChoiceConditions MathlibExt.GameTheory.Matching
open SlotSpecificPriorities

-- Smaller ranks are better. Slot 0 rejects both miles contracts; slot 1 accepts all three.
abbrev priority (b : Unit) (s : Fin 2) :
    MathlibExt.Order.StrictTotalOrder (Option { _x : Fin 3 // () = b }) :=
  StableMechanism.rankOrder (fun o => match o with
    | none => if s = 0 then 1 else 3
    | some x => if s = 0 then ![0, 2, 3] x.val else x.val.val)
    (by cases b; fin_cases s <;> decide)

-- The choice of business-class upgrades, with the cash-only slot served first.
noncomputable def policy : BranchChoiceFn (univ : Finset (Fin 3)) (fun _ => ()) () where
  choose Y := branchChoice ![true, true, false] (fun _ => ()) (fun _ => 2) priority Y ()
  choose_subset Y _ := by
    intro x hx
    obtain ⟨s, hs⟩ := mem_branchChoice.mp hx
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hs
    have h := (isSlotChoice_slotAssignment (agent := ![true, true, false])
      (branch := fun _ => ()) (q := fun _ => 2) (slotPrio := priority) Y () s).1
    rw [hm, mem_slotCandidates_some] at h
    exact h.1
  choose_branch _ _ _ _ := rfl

/-- **An airline upgrade policy fails unilateral substitutability.** A business-class branch
fills two slots in order. The first accepts only the cash upgrade `0` for `i`. The second ranks
`0` above the miles upgrades `1` for `i` and `2` for `j`, in that order, all above leaving the
slot empty. Customer `i` has higher frequent-flyer status than `j`. The branch chooses `{1}`
from `{1, 2}` and `{0, 2}` from `{0, 1, 2}`. Although `j` has no contract in `{1}`, the choice
violates unilateral substitutability with `Y = {1}`, `z = 2` and `z' = 0`.

Source: [S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*
(Section 4, Example 5)][kominers2016matching] (not read; unverified). -/
theorem not_isUnilaterallySubstitutable :
    policy.choose {1, 2} = {1} ∧ policy.choose {0, 1, 2} = {0, 2} ∧
      false ∉ agentsIn ![true, true, false] {1} ∧
      ¬ IsUnilaterallySubstitutable ![true, true, false] policy := by
  have miles : policy.choose {1, 2} = {1} := by
    simp only [policy]
    rw [eq_comm, ← isBranchChoice_iff]
    refine ⟨![none, some ⟨1, rfl⟩], ?_, by decide⟩
    unfold IsSlotChoice
    decide
  have cash : policy.choose {0, 1, 2} = {0, 2} := by
    simp only [policy]
    rw [eq_comm, ← isBranchChoice_iff]
    refine ⟨![some ⟨0, rfl⟩, some ⟨2, rfl⟩], ?_, by decide⟩
    unfold IsSlotChoice
    decide
  refine ⟨miles, cash, by decide, fun h => ?_⟩
  have reject := h 2 (mem_univ _) 0 (mem_univ _) {1} (subset_univ _) (by decide)
  rw [show ({2, 1} : Finset (Fin 3)) = {1, 2} by decide, miles,
    show ({2, 0, 1} : Finset (Fin 3)) = {0, 1, 2} by decide, cash] at reject
  exact reject (by decide) (by decide)

end Domains.Economics.Matching.AirlineUpgrade
