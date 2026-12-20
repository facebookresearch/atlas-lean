/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.LazySwitchChain

/-! Regression tests for switch-chain transitions, matching recovery, and small vertex sets. -/

namespace MathlibExtTest.Probability.LazySwitchChain

open MathlibExt.Probability.LazySwitchChain
open scoped BigOperators ENNReal

noncomputable section

-- The graph has edges 01 and 23, with vertex 4 isolated.
private def matchedVertices : Finset (Fin 5) := {0, 1, 2, 3}

private def fiveMate (u : Fin 5) : Fin 5 :=
  if u = 0 then 1 else if u = 1 then 0 else if u = 2 then 3 else 2

private lemma fiveGraph_adj_spec :
    (∀ u v : Fin 5, u ∈ matchedVertices ∧ fiveMate u = v →
      v ∈ matchedVertices ∧ fiveMate v = u) ∧
    ∀ u : Fin 5, ¬ (u ∈ matchedVertices ∧ fiveMate u = u) := by
  decide

private def fiveGraph : SimpleGraph (Fin 5) where
  Adj u v := u ∈ matchedVertices ∧ fiveMate u = v
  symm := ⟨fun {_ _} h ↦ fiveGraph_adj_spec.1 _ _ h⟩
  loopless := ⟨fiveGraph_adj_spec.2⟩

open Classical in
private def recovered : Matching matchedVertices :=
  (Matching.equivGraphsOn matchedVertices).symm ⟨fiveGraph, fun u ↦ by
    by_cases hu : u ∈ matchedVertices
    · rw [ite_eq_left hu, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      exact ⟨fiveMate u, ⟨hu, rfl⟩, fun _ hv ↦ hv.2.symm⟩
    · rw [ite_eq_right hu, SimpleGraph.degree_eq_zero]
      exact fun _ hv ↦ hu hv.1⟩

private lemma recovered_graph : recovered.graphOn = fiveGraph := by
  unfold recovered
  exact congrArg Subtype.val ((Matching.equivGraphsOn matchedVertices).apply_symm_apply _)

private lemma recovered_mate (u : matchedVertices) : (recovered.val u : Fin 5) = fiveMate u := by
  have h := (Matching.graphOn_adj_iff recovered u (recovered.val u)).2 ⟨u.property, rfl⟩
  rw [recovered_graph] at h
  exact h.2.symm

private lemma isolated_not_mem : (4 : Fin 5) ∉ matchedVertices := by decide

open Classical in
example : fiveGraph.degree 4 = 0 ∧ recovered.graphOn = fiveGraph ∧
    (recovered.val ⟨0, by simp [matchedVertices]⟩ : Fin 5) = 1 ∧
    (recovered.val ⟨1, by simp [matchedVertices]⟩ : Fin 5) = 0 ∧
    (recovered.val ⟨2, by simp [matchedVertices]⟩ : Fin 5) = 3 ∧
    (recovered.val ⟨3, by simp [matchedVertices]⟩ : Fin 5) = 2 := by
  refine ⟨?_, recovered_graph, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.degree_eq_zero]
    exact fun _ hv ↦ isolated_not_mem hv.1
  all_goals exact recovered_mate _

private def square : FourSet (Fin 4) := ⟨Finset.univ, by simp⟩

-- Delete 01 and 23; insert 02 and 13.
private def oldMate (v : Fin 4) : Fin 4 :=
  if v = 0 then 1 else if v = 1 then 0 else if v = 2 then 3 else 2

private def newMate (v : Fin 4) : Fin 4 :=
  if v = 0 then 2 else if v = 2 then 0 else if v = 1 then 3 else 1

private def liftMate (m : Matching (Fin 4)) : Matching square.val :=
  ⟨fun u ↦ ⟨m.val u, by simp [square]⟩,
    fun u ↦ Subtype.ext (m.property.1 u), fun u h ↦ m.property.2 u (congrArg Subtype.val h)⟩

private def oldMatching : Matching (Fin 4) := ⟨oldMate, by
  change (∀ v, oldMate (oldMate v) = v) ∧ ∀ v, oldMate v ≠ v
  decide⟩

private def newMatching : Matching (Fin 4) := ⟨newMate, by
  change (∀ v, newMate (newMate v) = v) ∧ ∀ v, newMate v ≠ v
  decide⟩

private def squareProposal : Proposal (Fin 4) :=
  ⟨square, ⟨(liftMate oldMatching, liftMate newMatching), by
    intro h
    have hv := congrArg (fun m : Matching square.val ↦ (m.val ⟨0, by simp [square]⟩ : Fin 4)) h
    change (1 : Fin 4) = 2 at hv
    contradiction⟩⟩

private lemma deleted_adj (u v : Fin 4) : squareProposal.deleted.Adj u v ↔ oldMate u = v := by
  change (liftMate _).graphOn.Adj u v ↔ _
  rw [Matching.graphOn_adj_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [square], h⟩⟩

private lemma inserted_adj (u v : Fin 4) : squareProposal.inserted.Adj u v ↔ newMate u = v := by
  change (liftMate _).graphOn.Adj u v ↔ _
  rw [Matching.graphOn_adj_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [square], h⟩⟩

private lemma valid : squareProposal.Valid squareProposal.deleted := by
  refine ⟨le_rfl, SimpleGraph.disjoint_left.mpr ?_⟩
  intro u v hnew hold
  have h : ∀ w, oldMate w ≠ newMate w := by decide
  exact h u (((deleted_adj u v).1 hold).trans ((inserted_adj u v).1 hnew).symm)

private lemma switch_result :
    squareProposal.apply squareProposal.deleted = squareProposal.inserted := by
  simp [squareProposal.apply_of_valid valid]

example : (squareProposal.apply squareProposal.deleted).Adj 0 2 ∧
    ¬ (squareProposal.apply squareProposal.deleted).Adj 0 1 := by
  rw [switch_result, inserted_adj, inserted_adj]
  decide

open Classical in
example : ∀ v : Fin 4, (squareProposal.apply squareProposal.deleted).degree v = 1 := by
  intro v
  rw [squareProposal.degree_apply]
  change (liftMate _).graphOn.degree v = 1
  rw [Matching.graphOn_degree]
  simp [square]

-- The deletion requirement fails in the empty graph.
example : squareProposal.apply ⊥ = ⊥ := by
  apply squareProposal.apply_of_not_valid
  intro h
  have : squareProposal.deleted.Adj 0 1 := (deleted_adj 0 1).2 rfl
  exact h.1 this

-- The insertion requirement fails in the complete graph, though all deletions exist.
example : squareProposal.apply ⊤ = ⊤ := by
  apply squareProposal.apply_of_not_valid
  intro h
  have : squareProposal.inserted.Adj 0 2 := (inserted_adj 0 2).2 rfl
  exact (SimpleGraph.disjoint_left.mp h.2 0 2 this) (by decide)

open Classical in
private def before : Realization (fun _ : Fin 4 ↦ 1) :=
  ⟨squareProposal.deleted, fun v ↦ by
    change (liftMate _).graphOn.degree v = 1
    rw [Matching.graphOn_degree]
    simp [square]⟩

open Classical in
private def after : Realization (fun _ : Fin 4 ↦ 1) :=
  ⟨squareProposal.inserted, fun v ↦ by
    change (liftMate _).graphOn.degree v = 1
    rw [Matching.graphOn_degree]
    simp [square]⟩

example : Fintype.card (Proposal (Fin 4)) = 6 := by
  rw [card_proposal, Fintype.card_fin]
  decide

-- Label the three matchings 0 = 01|23, 1 = 02|13, and 2 = 03|12.
private def thirdMate (v : Fin 4) : Fin 4 :=
  if v = 0 then 3 else if v = 3 then 0 else if v = 1 then 2 else 1

private lemma thirdMate_spec : (∀ v, thirdMate (thirdMate v) = v) ∧ ∀ v, thirdMate v ≠ v := by
  decide

private def squareMatching (i : Fin 3) : Matching (Fin 4) :=
  if i = 0 then oldMatching else if i = 1 then newMatching else ⟨thirdMate, thirdMate_spec⟩

private lemma squareMate_zero : ∀ i : Fin 3, (squareMatching i).val 0 = i.succ := by
  decide

private lemma otherMate_ne_old :
    ∀ (i : Fin 3) (v : Fin 4), i ≠ 0 → (squareMatching i).val v ≠ oldMate v := by
  decide

open Classical in
private def squareRealization (i : Fin 3) : Realization (fun _ : Fin 4 ↦ 1) :=
  ⟨(liftMate (squareMatching i)).graphOn, fun v ↦ by rw [Matching.graphOn_degree]; simp [square]⟩

private lemma squareRealization_adj (i : Fin 3) (u v : Fin 4) :
    (squareRealization i).val.Adj u v ↔ (squareMatching i).val u = v := by
  change (liftMate _).graphOn.Adj u v ↔ _
  rw [Matching.graphOn_adj_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [square], h⟩⟩

private lemma squareRealization_injective : Function.Injective squareRealization := by
  intro i j h
  have hi := (squareRealization_adj i 0 i.succ).2 (squareMate_zero i)
  rw [h] at hi
  have hs := (squareMate_zero j).symm.trans ((squareRealization_adj j 0 i.succ).1 hi)
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val hs.symm))

-- Enumerate all ordered pairs of different matchings, as (deleted, inserted).
private def squarePairs : Fin 6 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

private lemma squarePairs_spec :
    (∀ i, (squarePairs i).1 ≠ (squarePairs i).2) ∧
      (∀ i j, squarePairs i = squarePairs j → i = j) := by
  decide

private def sixProposals : Fin 6 ↪ Proposal (Fin 4) where
  toFun i := ⟨square, ⟨(liftMate (squareMatching (squarePairs i).1),
    liftMate (squareMatching (squarePairs i).2)), fun h ↦ squarePairs_spec.1 i
      (squareRealization_injective (Subtype.ext (congrArg Matching.graphOn h)))⟩⟩
  inj' i j h := squarePairs_spec.2 i j (Prod.ext
    (squareRealization_injective (Subtype.ext (congrArg Proposal.deleted h)))
    (squareRealization_injective (Subtype.ext (congrArg Proposal.inserted h))))

private lemma sixProposals_univ : Finset.univ.map sixProposals = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [card_proposal]

-- The first two proposals switch to their insertion; the other four hold.
private def outcome (i : Fin 6) : Fin 3 :=
  if (squarePairs i).1 = 0 then (squarePairs i).2 else 0

private lemma square_step (i : Fin 6) :
    (sixProposals i).step before = squareRealization (outcome i) := by
  apply Subtype.ext
  change (sixProposals i).apply before.val = (squareRealization (outcome i)).val
  by_cases h : (squarePairs i).1 = 0
  · have hdel : (sixProposals i).deleted = before.val :=
      congrArg (fun j ↦ (squareRealization j).val) h
    have hins : (squarePairs i).2 ≠ 0 := fun hz ↦ squarePairs_spec.1 i (h.trans hz.symm)
    have hvalid : (sixProposals i).Valid before.val := by
      refine ⟨hdel.le, SimpleGraph.disjoint_left.mpr ?_⟩
      intro u v hnew hold
      exact otherMate_ne_old _ u hins
        (((squareRealization_adj _ _ _).1 hnew).trans ((deleted_adj _ _).1 hold).symm)
    rw [(sixProposals i).apply_of_valid hvalid, hdel, sdiff_self, bot_sup_eq]
    simp only [outcome, ite_eq_left h]
    rfl
  · have hbad : ¬ (sixProposals i).Valid before.val := by
      intro hv
      have hd : (sixProposals i).deleted.Adj 0 ((squareMatching (squarePairs i).1).val 0) :=
        (squareRealization_adj _ _ _).2 rfl
      exact otherMate_ne_old _ 0 h ((deleted_adj _ _).1 (hv.1 hd)).symm
    rw [(sixProposals i).apply_of_not_valid hbad, outcome, ite_eq_right h]
    rfl

private lemma square_count (j : Fin 3) :
    proposalCount before (squareRealization j) =
      ((Finset.univ : Finset (Fin 6)).filter fun i ↦ outcome i = j).card := by
  classical
  rw [proposalCount, ← sixProposals_univ, Finset.filter_map, Finset.card_map]
  congr 1
  ext i
  simp [square_step, squareRealization_injective.eq_iff]

private lemma outcome_counts :
    ((Finset.univ : Finset (Fin 6)).filter fun i ↦ outcome i = 1).card = 1 ∧
    ((Finset.univ : Finset (Fin 6)).filter fun i ↦ outcome i = 2).card = 1 ∧
    ((Finset.univ : Finset (Fin 6)).filter fun i ↦ outcome i = 0).card = 4 := by
  decide

private lemma square_counts : proposalCount before after = 1 ∧
    proposalCount before (squareRealization 2) = 1 ∧ proposalCount before before = 4 := by
  change proposalCount before (squareRealization 1) = 1 ∧
    proposalCount before (squareRealization 2) = 1 ∧ proposalCount before (squareRealization 0) = 4
  simpa only [square_count] using outcome_counts

example : kernel before after = 1 / 12 ∧ kernel before before = 5 / 6 := by
  classical
  have hne : before ≠ after := fun h ↦ Fin.zero_ne_one (squareRealization_injective h)
  obtain ⟨ha, _, hb⟩ := square_counts
  constructor
  · rw [kernel, ite_eq_right hne, ha]
    norm_num
  · rw [kernel, ite_eq_left rfl, hb]
    norm_num

example : (∑ H, kernel before H) = 1 := sum_kernel (by simp) before

example : Fintype.card (Proposal (Fin 3)) = 0 := by
  rw [card_proposal, Fintype.card_fin]
  decide

open Classical in
private def emptyThree : Realization (fun _ : Fin 3 ↦ 0) :=
  ⟨⊥, fun _ ↦ by
    rw [SimpleGraph.degree_eq_zero]
    intro _ h
    exact h⟩

example : kernel emptyThree emptyThree = 1 / 2 := by
  simp [kernel_of_lt_four (V := Fin 3) (by simp)]

example : (∑ H, kernel emptyThree H) = 1 / 2 := sum_kernel_of_lt_four (by simp) emptyThree

private instance : Nonempty (Realization (fun _ : Fin 4 ↦ 1)) := ⟨before⟩

example : uniformReference _ before = uniformReference _ after := by simp

end

end MathlibExtTest.Probability.LazySwitchChain
