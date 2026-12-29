/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Matching.SlotSpecificBranchChoice

/-!
# Rejected contracts under slot-specific priorities

A branch fills its slots in order. Each slot ranks the null option alongside the offers
to that branch whose agents have not taken an earlier slot. The slots may rank the same
offers differently.

Two properties concern the resulting choice function `branchChoiceFn`. Bilateral
substitutability preserves the rejection of an offer when a second offer is added,
provided neither offer's agent appears in the original menu. The two offers may name
the same agent. Irrelevance of rejected contracts says that adding an offer the branch
rejects leaves its entire chosen set unchanged.

## References

* [S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*,
  Theoretical Economics 11 (2016), 683–710, §2.2.1, Definition 3 and Lemma 1, p. 689,
  for bilateral substitutability. For irrelevance of rejected contracts see footnote 17,
  p. 688, and Appendix Lemma A.1 and Claim 1, pp. 699–700][kominers2016matching].
-/

namespace Domains.Economics.Matching.SlotSpecificBranchChoice

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SlotSpecificPriorities
  Domains.Economics.Matching.BranchChoiceConditions

/-- **Slot-specific branch choice is bilaterally substitutable and ignores rejected contracts.**
Given a finite set of contracts, each branch fills its finitely many slots in order.
Each slot has a strict total order on the contracts with the branch and a null option.
It takes its best option among the null option and offers to the branch whose agents
were not taken earlier. The branch chooses the real contracts taken by its slots.
A branch with no slots chooses nothing.

For any branch and any menu of offers, suppose that neither of the agents named by two
contracts appears in the menu. If the branch rejects the first contract when it alone is
added, the branch still rejects it when both are added. The two agents may coincide.

Independently of the agents already present, adding a contract the branch rejects leaves
the chosen set unchanged. The menu may include contracts with other branches.

Source: [S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*,
Theoretical Economics 11 (2016), §2, pp. 686–687 for the rule, §2.2.1, Definition 3 and
Lemma 1, p. 689, and the proof on pp. 700–701 for bilateral substitutability][kominers2016matching].
For irrelevance of rejected contracts, footnote 17 on p. 688 treats a new offer, and
Appendix Lemma A.1 and Claim 1 on pp. 699–700 compare menus containing a further offer.
Here inserting a contract already present is also allowed and leaves the menu unchanged. -/
public theorem isBilaterallySubstitutable_and_satisfiesIRC
    {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (b : B) :
    IsBilaterallySubstitutable agent (branchChoiceFn agent branch q slotPrio b) ∧
      SatisfiesIRC (branchChoiceFn agent branch q slotPrio b) := by
  have cmp := slotAssignment_erase_and_union (agent := agent) (branch := branch)
    (q := q) (slotPrio := slotPrio) b
  -- The slot assignments agree even if the contract was already on the menu.
  have unchanged (Y : Finset X) (z : X)
      (hr : z ∉ branchChoice agent branch q slotPrio (insert z Y) b) :
      slotAssignment agent branch q slotPrio Y b =
        slotAssignment agent branch q slotPrio (insert z Y) b := by
    by_cases hz : z ∈ Y
    · rw [insert_eq_of_mem hz]
    · funext k
      have h := cmp.1 (insert z Y) z (mem_insert_self _ _) hr k
      rwa [erase_insert hz] at h
  constructor
  · intro z _ z' _ Y _ hz hz' hr hchosen
    rw [branchChoiceFn_choose] at hr hchosen
    rw [agentsIn] at hz hz'
    have hbase := unchanged Y z hr
    obtain ⟨ℓ, hℓ⟩ := mem_branchChoice.mp hchosen
    obtain ⟨m, hm, hval⟩ := Option.map_eq_some_iff.mp hℓ
    -- Before the second offer, the alleged winning contract was available at this slot.
    have hav : some m ∈ slotCandidates agent branch q (insert z Y) b
        (slotAssignment agent branch q slotPrio (insert z Y) b) ℓ := by
      rw [mem_slotCandidates_some]
      refine ⟨?_, ?_⟩
      · rw [hval]
        exact mem_insert_self _ _
      · intro k _ hk
        rw [← hbase] at hk
        obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hk
        have hmem := (isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio) Y b k).1
        rw [hu, mem_slotCandidates_some] at hmem
        exact hz (mem_image.mpr ⟨u.val, hmem.1, he.trans (congrArg agent hval)⟩)
    have hne : slotAssignment agent branch q slotPrio (insert z Y) b ℓ ≠ some m :=
      fun h => hr (mem_branchChoice.mpr ⟨ℓ, Option.map_eq_some_iff.mpr ⟨m, h, hval⟩⟩)
    have hbetter := (isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio)
      (insert z Y) b ℓ).2 _ hav hne
    -- The comparison uses branch-only menus. Filtering keeps the very same candidates.
    have restrictMenu (T : Finset X) :
        slotAssignment agent branch q slotPrio (T.filter fun x => branch x = b) b =
          slotAssignment agent branch q slotPrio T b := by
      have hs : (T.filter fun x => branch x = b).subtype (fun x => branch x = b) =
          T.subtype (fun x => branch x = b) := by
        ext x
        rw [mem_subtype, mem_subtype, mem_filter]
        exact ⟨And.left, fun hx => ⟨hx, x.property⟩⟩
      symm
      apply eq_slotAssignment
      intro k
      simpa only [IsSlotChoice, slotCandidates, hs] using
        (isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio) T b k)
    have hY : ∀ y ∈ Y, agent y ≠ agent z' :=
      fun y hy he => hz' (mem_image.mpr ⟨y, hy, he⟩)
    -- In either case all the new offers in W name one agent absent from U.
    have compareMenus (U W : Finset X) (hU : ∀ u ∈ U, agent u ≠ agent z')
        (hW : ∀ w ∈ W, agent w = agent z') (hUW : U ∪ W = insert z (insert z' Y))
        (hslots : slotAssignment agent branch q slotPrio U b =
          slotAssignment agent branch q slotPrio (insert z Y) b) : False := by
      have h := cmp.2 (agent z') (U.filter fun x => branch x = b)
        (W.filter fun x => branch x = b)
        (fun u hu => ⟨(mem_filter.mp hu).2, hU u (mem_filter.mp hu).1⟩)
        (fun w hw => ⟨(mem_filter.mp hw).2, hW w (mem_filter.mp hw).1⟩) ℓ
      rw [← filter_union, hUW, restrictMenu, restrictMenu, hslots, hm] at h
      rcases h with he | hlt
      · exact hne he.symm
      · exact (slotPrio b ℓ).irrefl _ ((slotPrio b ℓ).trans hbetter hlt)
    by_cases he : agent z = agent z'
    · -- Compare both contracts of the same agent with the original menu.
      refine compareMenus Y {z, z'} hY ?_ ?_ hbase
      · intro w hw
        rcases mem_insert.mp hw with hw | hw
        · exact (congrArg agent hw).trans he
        · exact congrArg agent (mem_singleton.mp hw)
      · rw [union_comm, insert_union, singleton_union]
    · refine compareMenus (insert z Y) {z'} ?_ ?_ ?_ rfl
      · intro y hy
        rcases mem_insert.mp hy with e | h
        · rw [e]
          exact he
        · exact hY y h
      · exact fun w hw => congrArg agent (mem_singleton.mp hw)
      · rw [union_comm, singleton_union, insert_comm]
  · intro z _ Y _ hr
    rw [branchChoiceFn_choose] at hr
    rw [branchChoiceFn_choose, branchChoiceFn_choose]
    unfold branchChoice
    rw [unchanged Y z hr]

end Domains.Economics.Matching.SlotSpecificBranchChoice
