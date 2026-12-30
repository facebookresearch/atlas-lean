/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Containers

/-!
# Affine intersections outside the two exceptional families

Represent each affine intersection by a vector with last coordinate one.
On passing to a subfamily, recompute both cutoffs. Pairs lost in this
step are bounded by applying the overlap estimate to each family.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)

/-- The lines share a vector in the affine chart with last coordinate one. -/
@[expose] public def Cross (A B : Line) : Prop :=
  ∃ x ∈ A.val ⊓ B.val, x 3 = 1

/-- A choice of affine intersection when one exists, or zero otherwise. -/
public noncomputable def location (p : Line × Line) : V := by
  classical
  exact if h : Cross p.1 p.2 then h.choose else 0

/-- Distinct lines meeting in the affine chart with neither a heavy point
nor a heavy surface in common, using the cutoffs of `S`. -/
@[expose] public def Good (S : Finset Line) (A B : Line) : Prop :=
  A ≠ B ∧ Cross A B ∧ SparsePair pointSets S A B ∧ SparsePair surfaces S A B

/-- Ordered pairs of distinct lines in `S` that meet in the affine chart
and satisfy both cutoffs for `S`. -/
@[expose] public noncomputable def edges (S : Finset Line) := pairs S (Good S)

variable {S T : Finset Line} {p : Line × Line} {A B : Line}

/-- At an affine crossing, the chosen location lies on both lines
and has last coordinate one. -/
public theorem Cross.spec (h : Cross p.1 p.2) :
    location p ∈ p.1.val ⊓ p.2.val ∧ location p 3 = 1 := by
  rw [location, dite_eq_left h]
  exact h.choose_spec

/-- A vector in the affine chart is nonzero. -/
public theorem affine_ne_zero {x : V} (h : x 3 = 1) : x ≠ 0 := by
  intro e
  simp [e] at h

/-- A good pair meets lightly for the ambient cutoff. -/
public theorem Good.light (h : Good S A B) : LightMeet S (cutoff S.card) A B := by
  obtain ⟨hne, ⟨x, hx, h₃⟩, hp, _⟩ := h
  have hn := affine_ne_zero h₃
  exact ⟨hne, x, hx, hn, hp _ ⟨x, hn, rfl⟩ hx.1 hx.2⟩

/-- For a subfamily `T ⊆ S`, any collection of edges of `S` with both endpoints
in `T` has size at most the edge count of `T` plus `4|T|` times the cutoff of `S`. -/
public theorem card_local (ht : T ⊆ S) {E : Finset (Line × Line)}
    (he : E ⊆ edges S) (hm : E ⊆ T ×ˢ T) :
    E.card ≤ (edges T).card + 4 * T.card * cutoff S.card := by
  classical
  let lost (C : Set (Set Line)) := pairs T fun a b =>
    SparsePair C S a b ∧ ¬SparsePair C T a b
  have hc : E ⊆ edges T ∪ (lost pointSets ∪ lost surfaces) := by
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (hm hp)
    obtain ⟨_, _, hn, hx, h₁, h₂⟩ := mem_pairs.mp (he hp)
    apply Finset.mem_union.mpr
    by_cases h : SparsePair pointSets T p.1 p.2
    · by_cases h' : SparsePair surfaces T p.1 p.2
      · exact .inl (mem_pairs.mpr ⟨ha, hb, hn, hx, h, h'⟩)
      · exact .inr (Finset.mem_union_right _ (mem_pairs.mpr ⟨ha, hb, h₂, h'⟩))
    · exact .inr (Finset.mem_union_left _ (mem_pairs.mpr ⟨ha, hb, h₁, h⟩))
  refine (Finset.card_le_card hc).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
    (newly_heavy pointSets_overlap ht) (newly_heavy surfaces_overlap ht)).trans ?_)
  rw [← Nat.add_mul, ← Nat.add_mul]

end MathlibExt.Geometry.MotionIncidences
