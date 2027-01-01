/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting spanning arborescences of a finite directed acyclic graph -/

@[expose] public section

namespace Digraph

variable {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V)

private abbrev Choices := (v : {v : V // v ≠ r}) → ↥(G.parentsOf v.val)

private def selected (s : Choices G r) : Digraph V where
  Adj a b := ∃ h : b ≠ r, (s ⟨b, h⟩).val = a

private theorem selected_le (s : Choices G r) : selected G r s ≤ G := by
  rintro a b ⟨h, rfl⟩
  exact mem_parentsOf.mp (s ⟨b, h⟩).property

private theorem selected_tree (s : Choices G r) (acyc : G.IsAcyclic) :
    (selected G r s).IsRootedTree r := by
  classical
  refine ⟨isAcyclic_of_le (selected_le G r s) acyc, ?_, ?_, ?_⟩
  · rintro u ⟨h, _⟩
    exact h rfl
  · intro v hv
    refine ⟨(s ⟨v, hv⟩).val, ⟨hv, rfl⟩, ?_⟩
    rintro u ⟨_, h⟩
    exact h.symm
  · intro v
    induction v using (isAcyclic_iff_wellFounded.mp acyc).induction with
    | h v ih =>
      by_cases hvr : v = r
      · subst v
        exact .refl
      · let u := s ⟨v, hvr⟩
        exact (ih u.val (mem_parentsOf.mp u.property)).tail ⟨hvr, rfl⟩

private noncomputable def chosen (T : {H : Digraph V // H ≤ G ∧ H.IsRootedTree r}) :
    Choices G r := fun v =>
  let h := T.property.2.2.2.1 v.val v.property
  ⟨h.exists.choose, mem_parentsOf.mpr (T.property.1 h.exists.choose_spec)⟩

private theorem chosen_adj (T : {H : Digraph V // H ≤ G ∧ H.IsRootedTree r})
    (v : {v : V // v ≠ r}) : T.val.Adj (chosen G r T v).val v.val :=
  (T.property.2.2.2.1 v.val v.property).exists.choose_spec

private noncomputable def choiceEquiv (acyc : G.IsAcyclic) :
    Choices G r ≃ {H : Digraph V // H ≤ G ∧ H.IsRootedTree r} where
  toFun s := ⟨selected G r s, selected_le G r s, selected_tree G r s acyc⟩
  invFun := chosen G r
  left_inv s := by
    funext v
    apply Subtype.ext
    obtain ⟨_, hv⟩ := chosen_adj G r ⟨selected G r s, selected_le G r s, selected_tree G r s acyc⟩ v
    exact hv.symm
  right_inv T := by
    apply Subtype.ext
    apply Digraph.ext
    funext u v
    apply propext
    constructor
    · rintro ⟨hv, rfl⟩
      exact chosen_adj G r T ⟨v, hv⟩
    · intro h
      have hv : v ≠ r := fun e => T.property.2.2.1 u (e ▸ h)
      exact ⟨hv, (T.property.2.2.2.1 v hv).unique (chosen_adj G r T ⟨v, hv⟩) h⟩

/-- For a finite directed acyclic graph `G` with decidable adjacency on vertices with
decidable equality, and any specified vertex `r`, the number of spanning subgraphs that
are rooted trees at `r` is the product of the indegrees of all vertices other than `r`.
The product is empty for a singleton graph; a nonroot with no parents gives count zero.

Sources: the parent-choice argument of Fuchs, Gittenberger and Mansouri, Australas.
J. Combin. 81 (2021), §3, p. 263, https://ajc.maths.uq.edu.au/v81.p257;
the arbitrary finite DAG form is derived here. -/
theorem card_spanning_rootedTrees [DecidableEq V] (acyc : G.IsAcyclic) :
    Nat.card {H : Digraph V // H ≤ G ∧ H.IsRootedTree r} =
      ∏ v : {v : V // v ≠ r}, (G.parentsOf v.val).card := by
  rw [← Nat.card_congr (choiceEquiv G r acyc)]
  change Nat.card ((v : {v : V // v ≠ r}) → ↥(G.parentsOf v.val)) = _
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun v _ => by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end Digraph
