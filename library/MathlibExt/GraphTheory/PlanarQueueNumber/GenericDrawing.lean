/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.GenericPlacement

/-! # Crossing-free drawings in general position -/

namespace PlanarQueueNumber.Geometry

open SimpleGraph Filter
open scoped Topology

/-- **Crossing-free straight-line drawing.** Two distinct drawn edges meet only at shared
endpoints. -/
@[expose] public def CrossingFree {V : Type*} (G : SimpleGraph V) (f : V → ℝ × ℝ) : Prop :=
  ∀ ⦃u v x y⦄, G.Adj u v → G.Adj x y → ({u, v} : Set V) ≠ {x, y} →
    Segment (f u) (f v) ∩ Segment (f x) (f y) ⊆ ({f u, f v} : Set (ℝ × ℝ)) ∩ {f x, f y}

/-- **Separation of nonincident edges.** Segments of edges with four distinct endpoints are
disjoint in this placement. -/
@[expose] public def Separated {V : Type*} (G : SimpleGraph V) (f : V → ℝ × ℝ) : Prop :=
  ∀ u v x y, G.Adj u v → G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    ¬ (Segment (f u) (f v) ∩ Segment (f x) (f y)).Nonempty

-- The intersection condition on all edge pairs implies separation of nonincident edges when the
-- placement is injective.
public theorem separated_of_free {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hi : Function.Injective f) (hf : CrossingFree G f) : Separated G f := by
  rintro u v x y huv hxy hux huy hvx hvy ⟨p, hp⟩
  have hne : ({u, v} : Set V) ≠ {x, y} := by
    intro he
    have hu : u ∈ ({u, v} : Set V) := Or.inl rfl
    rw [he] at hu
    exact hu.elim hux huy
  obtain ⟨ha, hb⟩ := hf huv hxy hne hp
  change p = f u ∨ p = f v at ha
  change p = f x ∨ p = f y at hb
  rcases ha with rfl | rfl
  · exact hb.elim (hi.ne hux) (hi.ne huy)
  · exact hb.elim (hi.ne hvx) (hi.ne hvy)

private theorem separated_near {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (h : Separated G f) : ∀ᶠ g in 𝓝 f, Separated G g := by
  dsimp [Separated]
  refine eventually_all.mpr fun u => eventually_all.mpr fun v => eventually_all.mpr fun x =>
    eventually_all.mpr fun y => ?_
  by_cases h' : G.Adj u v ∧ G.Adj x y ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y
  · obtain ⟨huv, hxy, hux, huy, hvx, hvy⟩ := h'
    have hc := closed_segment_contact (continuous_apply u) (continuous_apply v)
      (continuous_apply x) (continuous_apply y) (X := V → ℝ × ℝ)
    have hn : ∀ᶠ g in 𝓝 f, ¬ (Segment (g u) (g v) ∩ Segment (g x) (g y)).Nonempty :=
      hc.isOpen_compl.mem_nhds (x := f) (h u v x y huv hxy hux huy hvx hvy)
    exact hn.mono fun _ hg _ _ _ _ _ _ => hg
  · exact Eventually.of_forall fun _ a b c d e j => (h' ⟨a, b, c, d, e, j⟩).elim

private theorem free_of_general_position {V : Type*} {G : SimpleGraph V} {g : V → ℝ × ℝ}
    (hs : Separated G g) (ht : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → orient (g u) (g v) (g w) ≠ 0) :
    CrossingFree G g := by
  intro u v x y huv hxy hedge p hp
  obtain ⟨ha, hb⟩ := hp
  have joint {r s t : V} (hrs : G.Adj r s) (hrt : G.Adj r t) (hst : s ≠ t) :
      p ∈ Segment (g r) (g s) → p ∈ Segment (g r) (g t) → p = g r :=
    eq_start_of_mem_two_sides (ht r s t hrs.ne hrt.ne hst)
  by_cases hux : u = x
  · subst x
    have hvy : v ≠ y := by rintro rfl; exact hedge rfl
    have h := joint huv hxy hvy ha hb
    exact ⟨Or.inl h, Or.inl h⟩
  by_cases huy : u = y
  · subst y
    have hvx : v ≠ x := by rintro rfl; exact hedge (Set.pair_comm ..)
    rw [segment_rev] at hb
    have h := joint huv hxy.symm hvx ha hb
    exact ⟨Or.inl h, Or.inr h⟩
  by_cases hvx : v = x
  · subst x
    rw [segment_rev] at ha
    have h := joint huv.symm hxy huy ha hb
    exact ⟨Or.inr h, Or.inl h⟩
  by_cases hvy : v = y
  · subst y
    rw [segment_rev] at ha hb
    have h := joint huv.symm hxy.symm hux ha hb
    exact ⟨Or.inr h, Or.inr h⟩
  exact (hs u v x y huv hxy hux huy hvx hvy ⟨p, ha, hb⟩).elim

/-- **Perturbation to general position.** In any neighborhood of a placement of a finite graph
separating its nonincident edges, there is an injective crossing-free placement with every
distinct triple noncollinear. -/
public theorem generic_drawing_near {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hsep : Separated G f) {U : Set (V → ℝ × ℝ)} (hu : U ∈ 𝓝 f) :
    ∃ g ∈ U, Function.Injective g ∧ CrossingFree G g ∧
      ∀ u v w, u ≠ v → u ≠ w → v ≠ w → orient (g u) (g v) (g w) ≠ 0 := by
  let finiteV : Fintype V := Fintype.ofFinite V
  have hs := separated_near hsep
  obtain ⟨g, ⟨hU, hg⟩, hgi, ht⟩ := general_position_in_nhds f (U := U ∩ {g | Separated G g})
    (inter_mem hu hs)
  exact ⟨g, hU, hgi, free_of_general_position hg ht, ht⟩

/-- **General-position planar drawing.** A finite straight-line planar graph has an injective
crossing-free placement with no three vertices collinear. This includes isolated vertices and the
empty graph. -/
public theorem generic_drawing {V : Type*} [Finite V] {G : SimpleGraph V} (h : G.IsPlanar) :
    ∃ g : V → ℝ × ℝ, Function.Injective g ∧ CrossingFree G g ∧
      ∀ u v w, u ≠ v → u ≠ w → v ≠ w → orient (g u) (g v) (g w) ≠ 0 := by
  let finiteV : Fintype V := Fintype.ofFinite V
  rcases h with hempty | ⟨f, hi, _, hf⟩
  · refine ⟨fun _ => (0, 0), fun u => (hempty ⟨u⟩).elim, fun {u} => (hempty ⟨u⟩).elim, ?_⟩
    exact fun u => (hempty ⟨u⟩).elim
  · obtain ⟨g, _, hg⟩ := generic_drawing_near (separated_of_free hi hf) (U := Set.univ) univ_mem
    exact ⟨g, hg⟩

end PlanarQueueNumber.Geometry
