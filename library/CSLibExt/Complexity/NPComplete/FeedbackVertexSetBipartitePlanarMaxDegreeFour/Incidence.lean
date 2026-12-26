/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Network
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Translation

/-!
# Planarity of the network of subdivided fans

An incidence on a seam is assigned to its variable's cell. Subtracting the translation to
that cell recovers exactly the endpoint and direction checked in the stencil.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Sum Grid
open NormedSpace renaming normalize → dir

variable {m n : ℕ}

private def atCell (z : Index m n) := (z.1.val, z.2.val)

private def location : (Index m n × Var) ⊕ (Index m n × Row) → Point
  | inl (z, x) => base (atCell z) + variablePoint x
  | inr (z, c) => base (atCell z) + clausePoint c

private theorem inj : Function.Injective (location (m := m) (n := n)) := by
  have h {z w : Index m n} (he : atCell z = atCell w) : z = w :=
    Prod.ext (Fin.ext (Prod.mk.inj he).1) (Fin.ext (Prod.mk.inj he).2)
  rintro (⟨z, x⟩ | ⟨z, c⟩) (⟨w, y⟩ | ⟨w, d⟩) he
  · obtain ⟨hz, hx⟩ := placed_inj (a := inl x) (b := inl y) he
    exact congrArg inl (Prod.ext (h hz) (inl.inj hx))
  · have := (placed_inj (a := inl x) (b := inr d) he).2
    contradiction
  · have := (placed_inj (a := inr c) (b := inl y) he).2
    contradiction
  · obtain ⟨hz, hc⟩ := placed_inj (a := inr c) (b := inr d) he
    exact congrArg inr (Prod.ext (h hz) (inr.inj hc))

private theorem translate (z : Index m n) (k : Fin 3) (he : k = 1 → east z)
    (hs : k = 2 → south z) : base (atCell (shift z k)) = base (atCell z) + offset k := by
  by_cases h₁ : k = 1
  · have h := of_decide_eq_true (he h₁)
    simp [shift, h₁, atCell, base, offset, bump, h, mul_add]
  by_cases h₂ : k = 2
  · have h := of_decide_eq_true (hs h₂)
    simp [shift, h₂, atCell, base, offset, bump, h, mul_add]
  have hk : k = 0 := by omega
  simp [shift, hk, offset, Prod.ext_iff]

private theorem endpoints {M : Matrix m n} {z w : Index m n} {c : Row} {j : Fin 3}
    {x : Var} {i : Fin 12} {b : Bool} (h : (board M).Uses (z, c) j (w, x) i b) :
    location (inr (z, c)) = base (atCell w) + tip c j ∧
      location (inl (w, x)) = base (atCell w) + (line c j).1 := by
  obtain ⟨rfl, rfl, _, _, he, hs, _⟩ := uses h
  refine ⟨?_, rfl⟩
  rw [location, translate z _ he hs, tip]
  abel

private theorem incidence (M : Matrix m n) : Clear (board M).Incidence (plane ∘ location) := by
  have aux {a b} (h : (board M).Incidence a b) :
      ∃ z, ∃ e ∈ stencil, location b = base z + e.1 ∧ location a = base z + e.2 := by
    rcases a with s | ⟨z, c⟩ <;> rcases b with ⟨w, x⟩ | t <;> try exact False.elim h
    obtain ⟨j, i, b, hu⟩ := h
    exact ⟨atCell w, line c j, line_mem c j (uses hu).2.2.2.1,
      (endpoints hu).2, (endpoints hu).1⟩
  apply clear_of_stencil inj
  intro a b hab
  rcases hab with rfl | h | h
  · rcases a with ⟨z, x⟩ | ⟨z, c⟩
    · exact ⟨atCell z, _, center_mem (inl x), .inl ⟨rfl, rfl⟩⟩
    · exact ⟨atCell z, _, center_mem (inr c), .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨z, e, he, h'⟩ := aux h
    exact ⟨z, e, he, .inr h'⟩
  · obtain ⟨z, e, he, h'⟩ := aux h
    exact ⟨z, e, he, .inl h'⟩

/-- For every matrix of signed slots, the graph of the fully subdivided fans built on the
variable rings and clause cliques has a crossing-free straight-line drawing. -/
public theorem planar (M : Matrix m n) : (Fan.graph (board M).wiring).IsPlanar := by
  have hd := (board M).drawing (distinct M) (incidence M)
    (fun x => ray (M x.1).2 x.2) (fun x => ordered _ _) (by
      rintro ⟨z, c⟩ j ⟨w, x⟩ i b h
      have he : location (inr (z, c)) = location (inl (w, x)) + ray (M w).2 x (i, b) := by
        rw [(endpoints h).1, (uses h).2.2.2.2.2.2]
        change _ = base (atCell w) + variablePoint x + (tip c j - variablePoint x)
        abel
      simp only [Function.comp_apply, he, plane_add, add_sub_cancel_left])
  obtain ⟨p, hp⟩ := hd
  exact (board M).planar (unique M) hp

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
