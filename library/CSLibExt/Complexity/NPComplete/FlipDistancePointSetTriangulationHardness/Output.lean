/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Initial

/-!
# An endpoint description independent of any graph or core numbering

The two local tilings and the hidden-edge test can be stated with bounded indices
alone. For the exterior, use the integer predicate for the initial regular graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {I : Instance} {t : Coeff n}

/-- A directed edge of a cap fan, a crescent fan, or an extreme bridge path. -/
def LocalEdge (b : Slot n → Bool) (x y : Vertex n) :=
  (∃ u i j, Spoke 0 2 i j ∧ x = tip u i ∧ y = tip u j) ∨
  (∃ e r i j, Spoke 0 1 i j ∧ x = rowPt e r i ∧ y = rowPt e r j) ∨
  ∃ e i j, PathPair (b e) i j ∧ x = rowPt e true i ∧ y = rowPt e false j

/-- Both endpoints belong to one closed cap or one lens. -/
def Hidden (x y : Vertex n) := (∃ u, InCap u x ∧ InCap u y) ∨
  ∃ e, mark x = .inr e ∧ mark y = .inr e

/-- The undirected edge predicate for a full endpoint drawing. -/
def OutputEdge (t : Coeff n) (b : Slot n → Bool) (x y : Vertex n) :=
  (x ≠ y ∧ (LocalEdge b x y ∨ LocalEdge b y x)) ∨ (BaseEdge t x y ∧ ¬ Hidden x y)

namespace Model

variable (M : Model t I) (b : Slot n → Bool) (x y : Vertex n)

private theorem local_iff : (∃ r, M.piece none (fun _ => initial n) b r (M.idx x) (M.idx y)) ↔
    LocalEdge b x y := by
  constructor
  · rintro ⟨u | e,h⟩
    · obtain ⟨i,j,hij,hx,hy⟩ := h
      exact .inl ⟨u,i,j,hij,M.idx.injective hx,M.idx.injective hy⟩
    · rcases h with ⟨r,i,j,hij,hx,hy⟩ | ⟨i,j,hij,hx,hy⟩
      · exact .inr (.inl ⟨e,r,i,j,hij,M.idx.injective hx,M.idx.injective hy⟩)
      · exact .inr (.inr ⟨e,i,j,hij,M.idx.injective hx,M.idx.injective hy⟩)
  · rintro (⟨u,i,j,h,rfl,rfl⟩ | ⟨e,r,i,j,h,rfl,rfl⟩ | ⟨e,i,j,h,rfl,rfl⟩)
    · exact ⟨.inl u,i,j,h,rfl,rfl⟩
    · exact ⟨.inr e,.inl ⟨r,i,j,h,rfl,rfl⟩⟩
    · exact ⟨.inr e,.inr ⟨i,j,h,rfl,rfl⟩⟩

private theorem hide_iff : (∃ r, M.idx x ∈ M.region none r ∧ M.idx y ∈ M.region none r) ↔
    Hidden x y := by
  have cap (u : Fin n) (p : Vertex n) : M.idx p ∈ M.region none (.inl u) ↔ InCap u p := by
    simp [region,pocket,suffix,atCap,start,InCap]
  have lens (e : Slot n) (p : Vertex n) : M.idx p ∈ M.region none (.inr e) ↔ mark p = .inr e := by
    simp [region,chain]
  constructor
  · rintro ⟨u | e,hx,hy⟩
    · exact .inl ⟨u,(cap _ _).mp hx,(cap _ _).mp hy⟩
    · exact .inr ⟨e,(lens _ _).mp hx,(lens _ _).mp hy⟩
  · rintro (⟨u,hx,hy⟩ | ⟨e,hx,hy⟩)
    · exact ⟨.inl u,(cap _ _).mpr hx,(cap _ _).mpr hy⟩
    · exact ⟨.inr e,(lens _ _).mpr hx,(lens _ _).mpr hy⟩

/-- For a graph whose adjacency on the numbered vertices is `BaseEdge`, the closed
drawing with initial fans has adjacency `OutputEdge` for any choice of bits. -/
theorem output_iff {A : Graph I} (ha : ∀ x y, A.Adj (M.idx x) (M.idx y) ↔ BaseEdge t x y) :
    (M.draw none (fun _ => initial n) b A).Adj (M.idx x) (M.idx y) ↔ OutputEdge t b x y := by
  simp only [draw,inside,bundle,SimpleGraph.fromRel_adj,ha,OutputEdge,M.hide_iff,
    M.local_iff,ne_eq,M.idx.injective.eq_iff]

end Model

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
