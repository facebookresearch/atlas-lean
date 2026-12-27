/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.Groves

/-!
# Tests for phylogenetic groves

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (proofs of Propositions 3.9 and 3.12)][fischer2011groves] (not read; unverified).
-/

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.Groves

section

variable {α : Type*} [DecidableEq α]

example {S : Finset (Finset α)} {π : Finpartition S} {T : Finset α} (h : IsCrossTriple π T) :
    T.card = 3 :=
  (isCrossTriple_iff.mp h).1

-- The empty family is a grove, and the empty database offers no member to add.
example : IsMaximalGrove (IsGrove (α := α)) ∅ ∅ := by
  refine isMaximalGrove_iff.mpr ⟨le_rfl, isGrove_iff.mpr ?_, by simp⟩
  intro π
  apply groveCondition_iff.mpr
  rintro ⟨T, hT⟩
  obtain ⟨hcard, hsub, _⟩ := isCrossTriple_iff.mp hT
  have hT0 : T = ∅ := by simpa using hsub
  simp [hT0] at hcard

-- The empty database imposes no extra condition on the partition property.
example (G : Finset (Finset α) → Prop)
    (h : ∀ D : Finset (Finset α), D.Nonempty → ∃ π : Finpartition D,
      ∀ S, S ∈ π.parts ↔ S.Nonempty ∧ IsMaximalGrove G D S) : MaximalGrovesPartition G := by
  apply maximalGrovesPartition_iff.mpr
  intro D
  rcases D.eq_empty_or_nonempty with rfl | hD
  · refine ⟨⊥, fun S => ?_⟩
    refine iff_of_false (by simp) fun ⟨hne, hmax⟩ => hne.ne_empty ?_
    simpa using (isMaximalGrove_iff.mp hmax).1
  · exact h D hD

end

private def groveSample : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}}

-- In the 2-overlap graphs below, `{1,2,3}` and `{2,3,4}` are adjacent,
-- but `{1,2,3}` and `{1,4,5}` are not.
example : (twoOverlapGraph groveSample).Adj ⟨{1, 2, 3}, by decide⟩ ⟨{2, 3, 4}, by decide⟩ := by
  rw [twoOverlapGraph_adj]
  decide

example : ¬ (twoOverlapGraph ({{1, 2, 3}, {1, 4, 5}} : Finset (Finset ℕ))).Adj
    ⟨{1, 2, 3}, by decide⟩ ⟨{1, 4, 5}, by decide⟩ := by
  rw [twoOverlapGraph_adj]
  decide

-- For `groveSample`, `{1,2,4}` is a cross triple for the discrete partition but not for
-- the indiscrete partition. `{1,1,4}` fails the cross triple test for the discrete partition.
example : IsCrossTriple (⊥ : Finpartition groveSample) {1, 2, 4} ∧
    ¬ IsCrossTriple (Finpartition.indiscrete (a := groveSample) (by decide)) {1, 2, 4} ∧
    ¬ IsCrossTriple (⊥ : Finpartition groveSample) {1, 1, 4} := by
  simp only [isCrossTriple_iff]
  decide

-- The family `{{1,2,3},{1}}` passes the grove test for every partition but is not informative.
example : let A : Finset (Finset ℕ) := {{1, 2, 3}, {1}}
    IsGrove A ∧ ¬ IsInformativeGrove A := by
  intro A
  have h : ∀ π : Finpartition A, ∀ T, ¬ IsCrossTriple π T := by
    intro π T hT
    obtain ⟨_, hsub, hcross⟩ := isCrossTriple_iff.mp hT
    obtain ⟨B, hB, hX⟩ := π.exists_mem (a := {1, 2, 3}) (by decide)
    apply hcross B hB
    have hu : A.biUnion id = {1, 2, 3} := by decide
    rw [← hu] at hX
    exact hsub.trans (subset_biUnion_of_mem id hX)
  constructor
  · apply isGrove_iff.mpr
    intro π
    apply groveCondition_iff.mpr
    rintro ⟨T, hT⟩
    exact (h π T hT).elim
  · intro hA
    obtain ⟨_, π, P, hP⟩ := isInformativeGrove_iff.mp hA
    obtain ⟨t, ht, _⟩ := isInformativeFor_iff.mp hP
    exact h π _ ht

-- Realise an assignment by a binary refinement, then check *every* supertree of it.
-- The two restrictions force 12|3 and 23|4 respectively, hence the cross triplet 12|4.
example : ∃ P : TopologyAssignment groveSample, IsInformativeFor ⊥ P := by
  obtain ⟨H, hH, hsub⟩ := exists_isBinaryHierarchy_superset
    (S := groveSample.biUnion id) (F := {{1, 2}, {1, 2, 3}}) (by decide) (by decide) (by decide)
  let P : groveSample → Finset (Finset ℕ) := fun X => (H.image (· ∩ X.val)).erase ∅
  have hP : IsSupertree P H := isSupertree_iff.mpr ⟨hH, fun _ => rfl⟩
  refine ⟨⟨P, H, hP⟩, isInformativeFor_iff.mpr ⟨⟨1, 2, 4⟩, ?_, ?_⟩⟩
  · apply isCrossTriple_iff.mpr
    decide
  intro K hK
  rw [isSupertree_iff] at hK
  have h₁ := hK.2 ⟨{1, 2, 3}, by decide⟩
  have h₂ := hK.2 ⟨{2, 3, 4}, by decide⟩
  have ha : {1, 2} ∈ (K.image (· ∩ {1, 2, 3})).erase ∅ := by
    rw [h₁]
    exact mem_erase.mpr ⟨by decide, mem_image.mpr ⟨{1, 2}, hsub (by decide), by decide⟩⟩
  have hb : {2, 3} ∈ (K.image (· ∩ {2, 3, 4})).erase ∅ := by
    rw [h₂]
    exact mem_erase.mpr ⟨by decide, mem_image.mpr ⟨{1, 2, 3}, hsub (by decide), by decide⟩⟩
  obtain ⟨C, hC, hc⟩ := mem_image.mp (mem_of_mem_erase ha)
  obtain ⟨D, hD, hd⟩ := mem_image.mp (mem_of_mem_erase hb)
  have hc₁ : 1 ∈ C := (mem_inter.mp (hc.symm ▸ (show 1 ∈ ({1, 2} : Finset ℕ) by decide))).1
  have hc₂ : 2 ∈ C := (mem_inter.mp (hc.symm ▸ (show 2 ∈ ({1, 2} : Finset ℕ) by decide))).1
  have hd₂ : 2 ∈ D := (mem_inter.mp (hd.symm ▸ (show 2 ∈ ({2, 3} : Finset ℕ) by decide))).1
  have hd₃ : 3 ∈ D := (mem_inter.mp (hd.symm ▸ (show 3 ∈ ({2, 3} : Finset ℕ) by decide))).1
  refine ⟨C, hC, hc₁, hc₂, fun hc₄ => ?_⟩
  rcases hK.1.2.2.2.1 C hC D hD with h | h | h
  · have : 4 ∈ D ∩ ({2, 3, 4} : Finset ℕ) := mem_inter.mpr ⟨h hc₄, by decide⟩
    rw [hd] at this
    exact absurd this (by decide)
  · have : 3 ∈ C ∩ ({1, 2, 3} : Finset ℕ) := mem_inter.mpr ⟨h hd₃, by decide⟩
    rw [hc] at this
    exact absurd this (by decide)
  · exact disjoint_left.mp h hc₂ hd₂
