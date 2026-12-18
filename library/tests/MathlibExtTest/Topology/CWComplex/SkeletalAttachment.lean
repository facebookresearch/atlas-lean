/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.SkeletalAttachment

/-!
# Tests for the categorical presentation of a classical CW complex
-/

open CategoryTheory Limits Topology Set Metric
open Topology.RelCWComplex.SkeletalAttachment

noncomputable section

namespace MathlibExtTest.CWSkeletalAttachment

private abbrev V := Fin 2 → ℝ
private abbrev D := closedBall (0 : V) 1
private abbrev S := sphere (0 : V) 1

-- A square with its whole boundary as base and exactly one relative two-cell. The
-- characteristic map on the maximum-norm disk is literally the identity.
private abbrev label (n : ℕ) := PLift (n = 2)
private def chart (n : ℕ) (i : label n) : PartialEquiv (Fin n → ℝ) V :=
  i.down ▸ PartialEquiv.ofSet (ball 0 1)

private instance : RelCWComplex D S where
  cell := label
  map := chart
  source_eq := by rintro n ⟨rfl⟩; rfl
  continuousOn := by rintro n ⟨rfl⟩; exact continuous_id.continuousOn
  continuousOn_symm := by rintro n ⟨rfl⟩; exact continuous_id.continuousOn
  pairwiseDisjoint' := by rintro ⟨_, ⟨rfl⟩⟩ _ ⟨_, ⟨rfl⟩⟩ _ h; exact (h rfl).elim
  disjointBase' := by
    rintro _ ⟨rfl⟩; change Disjoint (id '' ball (0 : V) 1) S
    rw [Set.image_id]; exact Set.disjoint_left.mpr (fun x hx hs ↦ (ne_of_lt hx) hs)
  mapsTo := by rintro _ ⟨rfl⟩; exact ⟨fun _ ↦ ∅, fun _ hx ↦ Or.inl hx⟩
  closed' := by
    intro T hT h; have hc := h.1 2 ⟨rfl⟩
    change IsClosed (T ∩ id '' D) at hc; rwa [Set.image_id, inter_eq_left.mpr hT] at hc
  isClosedBase := isClosed_sphere
  union' := by
    apply subset_antisymm
    · apply union_subset sphere_subset_closedBall
      apply iUnion₂_subset; rintro _ ⟨rfl⟩; change id '' D ⊆ D; rw [Set.image_id]
    · exact subset_union_of_subset_right (subset_iUnion₂_of_subset 2 ⟨rfl⟩ (by simp [chart])) _

private def twoCell : RelCWComplex.cell D 2 := (⟨rfl⟩ : label 2)

-- There is one categorical cell, in dimension two. In its coordinates, a boundary point
-- comes from the disk-boundary inclusion, while the center survives outside the base.
example : ∃ γ : (presentation D).Cells, (∀ δ, δ = γ) ∧ γ.j = 2 := by
  refine ⟨presentedCell D 2 twoCell, ?_, rfl⟩
  intro δ; obtain ⟨⟨n, i⟩, rfl⟩ := (cellsEquiv D).surjective δ
  obtain ⟨rfl⟩ := i; exact cellsEquiv_apply D 2 twoCell

example : ∃ e : D ≃ₜ TopCat.disk.{0} 2,
    (∀ z : D, ((presentedCell D 2 twoCell).ι (e z)).val = z.val) ∧
    (∀ z : D, z.val ∈ S ↔ e z ∈ range (TopCat.diskBoundaryInclusion 2)) ∧
    e (⟨0, mem_closedBall_self zero_le_one⟩ : D) ∉ range (TopCat.diskBoundaryInclusion 2) := by
  obtain ⟨e, he, hs⟩ := exists_characteristic_coordinates D 2
  refine ⟨e, he twoCell, hs, ?_⟩
  rw [← hs]; simp

-- Three distinct vertices remain distinct cells. The absolute presentation starts at the
-- categorical initial object and has the literal classical carrier as target.
example : TopCat.CWComplex (TopCat.of (univ : Set (Fin 3))) :=
  CWComplex.categoricalPresentation _

example : ∃ e : Fin 3 ≃ (attachments (univ : Set (Fin 3)) 0).ι,
    e 0 ≠ e 2 ∧ IsEmpty (attachments (univ : Set (Fin 3)) 1).ι := by
  let C := (univ : Set (Fin 3))
  let e : Fin 3 ≃ (attachments C 0).ι := (Equiv.Set.univ (Fin 3)).symm.trans (labelEquiv C 0)
  refine ⟨e, e.injective.ne (by decide), ⟨fun x ↦ ?_⟩⟩
  exact ((labelEquiv C 1).symm x).elim

end MathlibExtTest.CWSkeletalAttachment
