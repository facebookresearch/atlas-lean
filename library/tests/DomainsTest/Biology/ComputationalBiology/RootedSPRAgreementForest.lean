/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.RootedSPRAgreementForest

/-!
# Tests for the rooted SPR distance theorem

* A tree is at rSPR distance zero from itself, so its maximum agreement forest number with
  itself is zero too.
* The partition into singletons is a rooted agreement forest, so the theorem bounds the rSPR
  distance of any two trees by the number of labels, the root included, minus one. This
  exercises the direction of the theorem that builds a sequence of operations from a forest.
-/

namespace DomainsTest.Biology.ComputationalBiology.RootedSPRAgreementForest

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The maximum agreement forest number of a tree with itself is zero, because no rSPR
operation is needed. -/
theorem rootedMafNumber_self (ρ : Y) (T : UnrootedBinaryTree Y) :
    rootedMafNumber ρ T T = 0 := by
  rw [← rsprDist_eq_rootedMafNumber]
  exact Nat.eq_zero_of_le_zero <| Nat.sInf_le
    ⟨fun _ => T, rfl, ⟨RelIso.refl _, fun _ => rfl⟩, fun i => i.elim0⟩

omit [Fintype Y] [DecidableEq Y] in
/-- The minimal subtree spanned by one taxon is its leaf. -/
theorem spanVerts_singleton (T : UnrootedBinaryTree Y) (x : Y) :
    spanVerts T {x} = {(T.label x : T.V)} := by
  ext v
  simp only [spanVerts, Finset.mem_singleton, exists_eq_left, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, hv⟩
    rw [SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 hp)] at hv
    simpa using hv
  · rintro rfl
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

/-- The rSPR distance of any two trees is at most the number of labels, the root included,
minus one: the partition into singletons is a rooted agreement forest. -/
theorem rsprDist_le (ρ : Y) (T T' : UnrootedBinaryTree Y) :
    rsprDist ρ T T' ≤ Fintype.card Y - 1 := by
  have hcard : 0 < Fintype.card Y := Fintype.card_pos_iff.2 ⟨ρ⟩
  rw [rsprDist_eq_rootedMafNumber]
  refine Nat.sInf_le ⟨⊥, ⟨?_, ?_⟩, ?_⟩
  · intro L hL
    obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hL
    intro a ha b hb c hc hnd
    rw [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    simp at hnd
  · intro L hL L' hL' hLL'
    obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hL
    obtain ⟨y, -, rfl⟩ := Finpartition.mem_bot_iff.1 hL'
    have hxy : x ≠ y := fun h => hLL' (h ▸ rfl)
    simp only [spanVerts_singleton, Set.disjoint_singleton]
    exact ⟨fun h => hxy (T.label.injective (Subtype.ext h)),
      fun h => hxy (T'.label.injective (Subtype.ext h))⟩
  · rw [Finpartition.card_bot, Finset.card_univ]
    omega

end DomainsTest.Biology.ComputationalBiology.RootedSPRAgreementForest
