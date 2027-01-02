/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Costs of finite covers by marked sets

On a join semilattice with bottom, the cost of an element is the infimum of the total
nonnegative weights of its finite marked covers, or infinity if there is no cover. This cost
vanishes at bottom, is monotone in the element, and is subadditive on binary joins.

## References

* [M. Talagrand, *Maharam's problem* (§3, equations (3.1)–(3.2))][talagrand2006maharam]
-/

@[expose] public section

open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- An element with distinguished coordinate indices and a finite nonnegative cost. -/
structure Mark (B : Type*) where
  /-- Element covered by this mark. -/
  carrier : B
  /-- The coordinates used by the construction of this mark. -/
  indices : Finset ℕ
  /-- Cost charged when using the mark. -/
  weight : ℝ≥0

variable {B : Type*} [SemilatticeSup B] [OrderBot B]

/-- Finite subfamilies whose joins cover `a`. -/
def Covers (C : Set (Mark B)) (a : B) (F : Finset (Mark B)) : Prop :=
  (↑F : Set (Mark B)) ⊆ C ∧ a ≤ F.sup Mark.carrier

/-- Infimum of the prices of all finite covers. -/
noncomputable def coverCost (C : Set (Mark B)) (a : B) : ℝ≥0∞ :=
  ⨅ F : {F // Covers C a F}, ∑ m ∈ F.val, (m.weight : ℝ≥0∞)

/-- Any particular finite cover supplies an upper bound. -/
theorem coverCost_le {C : Set (Mark B)} {a : B} {F : Finset (Mark B)} (hF : Covers C a F) :
    coverCost C a ≤ ∑ m ∈ F, (m.weight : ℝ≥0∞) :=
  iInf_le (fun G : {G // Covers C a G} ↦ ∑ m ∈ G.val, (m.weight : ℝ≥0∞)) ⟨F, hF⟩

/-- A strict upper bound on the cost is witnessed by one finite cover. -/
theorem coverCost_lt_iff {C : Set (Mark B)} {a : B} {r : ℝ≥0∞} : coverCost C a < r ↔
    ∃ F : Finset (Mark B), Covers C a F ∧ ∑ m ∈ F, (m.weight : ℝ≥0∞) < r := by
  simp [coverCost, iInf_lt_iff]

/-- Adding potential covers can only lower prices. -/
theorem coverCost_antitone {C D : Set (Mark B)} (h : C ⊆ D) (a : B) :
    coverCost D a ≤ coverCost C a :=
  le_iInf fun F ↦ coverCost_le ⟨F.property.1.trans h, F.property.2⟩

/-- Covering a smaller element costs no more. -/
theorem coverCost_mono (C : Set (Mark B)) : Monotone (coverCost C) := fun _ _ h ↦
  le_iInf fun F ↦ coverCost_le ⟨F.property.1, h.trans F.property.2⟩

/-- The empty family covers bottom. -/
@[simp] theorem coverCost_bot (C : Set (Mark B)) : coverCost C ⊥ = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using coverCost_le (C := C) (a := ⊥) (F := ∅) (by simp [Covers])

/-- A single member of a class covers its carrier. -/
theorem coverCost_le_weight {C : Set (Mark B)} {m : Mark B} (hm : m ∈ C) :
    coverCost C m.carrier ≤ m.weight := by
  simpa using coverCost_le (C := C) (a := m.carrier) (F := {m}) (by simp [Covers, hm])

/-- Combining two finite covers proves subadditivity. -/
theorem coverCost_sup_le (C : Set (Mark B)) (a b : B) :
    coverCost C (a ⊔ b) ≤ coverCost C a + coverCost C b := by
  classical
  unfold coverCost
  rw [ENNReal.iInf_add]
  refine le_iInf fun F ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun G ↦ ?_
  have hu : Covers C (a ⊔ b) (F.val ∪ G.val) := by
    refine ⟨by simpa using Set.union_subset F.property.1 G.property.1, ?_⟩
    rw [Finset.sup_union]
    exact sup_le_sup F.property.2 G.property.2
  refine (coverCost_le hu).trans ?_
  rw [← Finset.sum_union_inter]
  exact le_self_add

end MathlibExt.MeasureTheory.Talagrand
