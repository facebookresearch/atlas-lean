/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto

/-! # Recovering face membership from two-sided edge incidences -/

namespace PlanarQueueNumber.Dual

/-- **Dual edge boundary.** The boundary of a set of faces consists of edges with exactly one
incident face in the set. Both incident faces are given, including the exterior face on an outer
edge. -/
@[expose] public def boundary {D E : Type*} (left right : E → D) (s : Set D) : Set E :=
  {e | ¬ (left e ∈ s ↔ right e ∈ s)}

/-- **Dual step.** A dual step crosses one edge in either direction. -/
@[expose] public def step {D E : Type*} (left right : E → D) (a b : D) : Prop :=
  ∃ e, left e = a ∧ right e = b ∨ left e = b ∧ right e = a

/-- **A boundary determines its exterior-free side.** In a dual connected to the exterior, two
face sets not containing the exterior are equal if their edge boundaries are equal. No planarity
or finiteness assumption is needed. -/
public theorem eq_of_boundary_eq {D E : Type*} {left right : E → D} {ext : D}
    (conn : ∀ x, Relation.ReflTransGen (step left right) ext x) {a b : Set D}
    (ha : ext ∉ a) (hb : ext ∉ b) (he : boundary left right a = boundary left right b) : a = b := by
  classical
  have atEdge (e : E) : (left e ∈ a ↔ right e ∈ a) ↔ (left e ∈ b ↔ right e ∈ b) := by
    have he' : e ∈ boundary left right a ↔ e ∈ boundary left right b := he ▸ Iff.rfl
    unfold boundary at he'
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _)) at he'
    tauto
  ext x
  induction conn x with
  | refl => exact ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩
  | tail _ h ih =>
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · have hh := atEdge e
      tauto
    · have hh := atEdge e
      tauto

/-- **Boundary of an intersection.** If every boundary edge exclusive to either set has neither
incident face in the other set, the boundary of their intersection is contained in their common
boundary. -/
public theorem boundary_inter_subset {D E : Type*} {left right : E → D} {a b : Set D}
    (ha : ∀ e ∈ boundary left right a \ boundary left right b, left e ∉ b ∧ right e ∉ b)
    (hb : ∀ e ∈ boundary left right b \ boundary left right a, left e ∉ a ∧ right e ∉ a) :
    boundary left right (a ∩ b) ⊆ boundary left right a ∩ boundary left right b := by
  classical
  intro e
  specialize ha e
  specialize hb e
  simp only [boundary, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq] at *
  tauto

/-- **Disjointness from boundary exclusion.** A boundary supported on a common set of edges must
vanish if that set contains no nonempty face boundary. In a connected dual this proves the two
exterior-free regions disjoint. -/
public theorem disjoint_of_boundary_exclusion {D E : Type*} {left right : E → D} {ext : D}
    (conn : ∀ x, Relation.ReflTransGen (step left right) ext x) {a b : Set D} (hext : ext ∉ a)
    (ha : ∀ e ∈ boundary left right a \ boundary left right b, left e ∉ b ∧ right e ∉ b)
    (hb : ∀ e ∈ boundary left right b \ boundary left right a, left e ∉ a ∧ right e ∉ a)
    (noCycle : ∀ s, boundary left right s ⊆ boundary left right a ∩ boundary left right b →
      boundary left right s = ∅) : Disjoint a b := by
  apply Set.disjoint_iff_inter_eq_empty.mpr
  apply eq_of_boundary_eq (a := a ∩ b) (b := ∅) conn (fun h => hext h.1) (Set.notMem_empty ext)
  rw [noCycle _ (boundary_inter_subset ha hb)]
  ext
  simp [boundary]

end PlanarQueueNumber.Dual
