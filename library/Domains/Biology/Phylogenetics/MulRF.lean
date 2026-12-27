/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MajorityRulePlusSupertree

/-!
# Robinson–Foulds supertrees of multi-labelled trees

An `InputTree (S × X)` has leaves identified by species and copy index. Its internal splits
are on **copies**, not species, so contracting a single edge erases exactly one split. Pendant
splits are implicit. All splits are oriented away from the anchor (or its species).
-/

@[expose] public section

namespace Phylogenetics.MulRF

open Finset MajorityRulePlus MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

variable {α S X : Type} [DecidableEq α] [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]

-- The anchor's own pendant edge is represented by the other leaves. No edge on one leaf.
def pendantSides (U : Finset α) (a : α) : Finset (Finset α) :=
  (insert (U.erase a) ((U.erase a).image ({·}))).erase ∅

variable (M : InputTree (S × X))

-- A split survives precisely when no species occurs on both sides.
def separating (F : Finset (Finset (S × X))) : Finset (Finset (S × X)) :=
  F.filter fun A => Disjoint (A.image Prod.fst) ((M.leaves \ A).image Prod.fst)

-- C(M) tests *all* original edges, even the pendant ones, before forgetting copy indices.
def inducedSplits : Finset (Finset S) :=
  (separating M (M.splits ∪ pendantSides M.leaves M.anchor)).image (·.image Prod.fst)

theorem valid_subset [Fintype α] {L : Finset α} {a : α} {F H : Finset (Finset α)}
    (h : IsTreeOn L a F) (hsub : H ⊆ F) : IsTreeOn L a H :=
  ⟨h.1, fun C hC => h.2.1 C (hsub hC), fun C hC D hD => h.2.2 C (hsub hC) D (hsub hD)⟩

-- X(M) contracts only internal edges.
def collapse : InputTree (S × X) :=
  { M with splits := separating M M.splits, valid := valid_subset M.valid (filter_subset _ _) }

-- On each remaining internal split, keeping one copy per species is just taking the image;
-- the retained leaves also give all pendant splits.
def reducedSplits : Finset (Finset S) :=
  (collapse M).splits.image (·.image Prod.fst) ∪
    pendantSides (M.leaves.image Prod.fst) M.anchor.1

-- Intersecting with the observed species discards absent taxa. The anchor is observed,
-- so only the side away from it can become empty. Finset.image merges repeated traces.
noncomputable def restrictedSplits (T : UnrootedBinaryTree S) : Finset (Finset S) :=
  ((clusterSet T M.anchor.1).image (· ∩ M.leaves.image Prod.fst)).erase ∅

noncomputable def reducedRF (T : UnrootedBinaryTree S) : ℕ :=
  (restrictedSplits M T ∆ reducedSplits M).card

-- The reduction can be unresolved; when it is binary on all species, this is exactly rfDist.
theorem reducedRF_eq_rfDist (T U : UnrootedBinaryTree S)
    (hS : M.leaves.image Prod.fst = univ) (hU : reducedSplits M = clusterSet U M.anchor.1) :
    reducedRF M T = rfDist M.anchor.1 T U := by
  have h : ∅ ∉ clusterSet T M.anchor.1 := fun he =>
    not_nonempty_empty (((isBinaryHierarchy_clusterSet T M.anchor.1).2.1 _ he).1)
  simp [reducedRF, restrictedSplits, hS, hU, h, rfDist]

-- Pull each species side back to all its copies. A species pendant edge can become internal
-- when copies are added; new pendant edges at individual copies need not be stored.
def expand (H : Finset (Finset S)) : Finset (Finset (S × X)) :=
  (H.image fun A => M.leaves.filter (fun p => p.1 ∈ A)).filter fun B =>
    2 ≤ B.card ∧ 2 ≤ (M.leaves \ B).card

theorem expand_valid (T : UnrootedBinaryTree S) :
    IsTreeOn M.leaves M.anchor (expand M (clusterSet T M.anchor.1)) := by
  let liftSide := fun A : Finset S => M.leaves.filter (fun p => p.1 ∈ A)
  have away {A} (hA : A ∈ clusterSet T M.anchor.1) : M.anchor ∉ liftSide A :=
    fun h => notMem_of_mem_clusterSet T M.anchor.1 hA (mem_filter.mp h).2
  have mono {A B} (h : A ⊆ B) : liftSide A ⊆ liftSide B :=
    fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, h (mem_filter.mp hp).2⟩
  refine ⟨M.valid.1, ?_, ?_⟩
  · intro C hC
    obtain ⟨h, hsize⟩ := mem_filter.mp hC
    obtain ⟨A, hA, rfl⟩ := mem_image.mp h
    exact ⟨filter_subset _ _, away hA, hsize⟩
  · intro C hC D hD
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_filter.mp hC).1
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_filter.mp hD).1
    apply (compatible_iff_nested_or_disjoint (away hA) (away hB)).mpr
    rcases (isBinaryHierarchy_clusterSet T M.anchor.1).2.2.2.1 A hA B hB with h | h | h
    · exact Or.inl (mono h)
    · exact Or.inr (Or.inl (mono h))
    · exact Or.inr (Or.inr (disjoint_left.mpr fun _ hp hq =>
        disjoint_left.mp h (mem_filter.mp hp).2 (mem_filter.mp hq).2))

-- Vertices are valid, possibly unresolved trees on a fixed set of leaves. An undirected
-- step contracts one internal edge or performs the inverse refinement.
def editGraph [Fintype α] (L : Finset α) (a : α) :
    SimpleGraph {F // IsTreeOn L a F} :=
  SimpleGraph.fromRel fun F H => ∃ A ∈ F.val, H.val = F.val.erase A

-- Every tree contracts to the star, so graph distance never uses its disconnected default.
theorem reachesStar [Fintype α] {L : Finset α} {a : α} (F : Finset (Finset α))
    (h : IsTreeOn L a F) :
    (editGraph L a).Reachable ⟨F, h⟩ ⟨∅, h.1, by simp, by simp⟩ := by
  induction F using Finset.induction_on with
  | empty => exact SimpleGraph.Reachable.rfl
  | @insert A F hA ih =>
    have hF := valid_subset h (subset_insert A F)
    refine SimpleGraph.Reachable.trans ?_ (ih hF)
    apply SimpleGraph.Adj.reachable
    rw [editGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun e => hA ((show insert A F = F from congrArg Subtype.val e) ▸ mem_insert_self A F),
      Or.inl ⟨A, mem_insert_self A F, (erase_insert hA).symm⟩⟩

-- Copies of a species are interchangeable at the extension endpoint: each internal side
-- there contains either all of them or none. Any identification gives this same endpoint.
noncomputable def editDistance (T : UnrootedBinaryTree S) : ℕ :=
  (editGraph M.leaves M.anchor).dist ⟨M.splits, M.valid⟩
    ⟨expand M (clusterSet T M.anchor.1), expand_valid M T⟩

end Phylogenetics.MulRF
