/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Fan
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Lift

/-!
# Combining disjoint local tilings

Only the rims have to be noncrossing globally. A rim crossing a local edge would have
to belong to the same region, where it is already part of the tiling.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {N : ℕ} {ι : Type} {I J : Instance}

/-- Combine the directed edges from all regions into a single undirected simple graph. -/
def bundle (E : ι → Fin N → Fin N → Prop) :=
  SimpleGraph.fromRel (fun x y => ∃ r, E r x y)

/-- A bundle edge belongs to some region in at least one orientation. -/
theorem from_bundle {E : ι → Fin N → Fin N → Prop} {x y : Fin N}
    (h : (bundle E).Adj x y) : ∃ r, E r x y ∨ E r y x := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with ⟨r,h⟩ | ⟨r,h⟩
  · exact ⟨r,.inl h⟩
  · exact ⟨r,.inr h⟩

/-- Every directed edge with distinct endpoints appears in the bundle. -/
theorem to_bundle {E : ι → Fin N → Fin N → Prop} {x y : Fin N} {r : ι}
    (hn : x ≠ y) (h : E r x y) : (bundle E).Adj x y := by
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn,.inl ⟨r,h⟩⟩

/-- The graph is pairwise noncrossing in the specified coordinates. -/
def Planar (P : Fin N → ℝ × ℝ) (G : SimpleGraph (Fin N)) :=
  ∀ a b x y, G.Adj a b → G.Adj x y → ¬ Crosses P a b x y

/-- On disjoint cells, local tilings give a filling if their union contains the mapped
rim and the mapped rim is planar. -/
theorem Partition.combine (P : Partition I J ι) {E : ι → Fin J.1 → Fin J.1 → Prop}
    (disj : ∀ r s x, x ∈ P.cell r → x ∈ P.cell s → r = s)
    (tile : ∀ r, Tiling (pts J) (P.cell r) (E r)) (hr : P.rim.map P.embed ≤ bundle E)
    (hp : Planar (pts J) (P.rim.map P.embed)) : P.Filling (bundle E) := by
  have loc {x y} (h : (bundle E).Adj x y) :
      ∃ r, x ∈ P.cell r ∧ y ∈ P.cell r ∧ (E r x y ∨ E r y x) := by
    obtain ⟨r,h|h⟩ := from_bundle h
    · obtain ⟨_,hx,hy⟩ := (tile r).ends _ _ h
      exact ⟨r,hx,hy,.inl h⟩
    · obtain ⟨_,hy,hx⟩ := (tile r).ends _ _ h
      exact ⟨r,hx,hy,.inr h⟩
  have same {r x y} (hx : x ∈ P.cell r) (h : (bundle E).Adj x y) : E r x y ∨ E r y x := by
    obtain ⟨s,hs,_,he⟩ := loc h
    rwa [disj _ _ _ hx hs]
  have nc {r x y a b} (hx : x ∈ P.cell r) (ha : a ∈ P.cell r)
      (h : (bundle E).Adj x y) (h' : (bundle E).Adj a b) : ¬ Crosses (pts J) x y a b := by
    intro hc
    rcases same hx h with h₁ | h₁ <;> rcases same ha h' with h₂ | h₂
    · exact (tile r).planar _ _ _ _ h₁ h₂ hc
    · exact (tile r).planar _ _ _ _ h₁ h₂ hc.swap_right
    · exact (tile r).planar _ _ _ _ h₁ h₂ hc.swap_left
    · exact (tile r).planar _ _ _ _ h₁ h₂ hc.swap_left.swap_right
  constructor
  · intro x y h
    obtain ⟨r,hx,hy,_⟩ := loc h
    exact ⟨h.ne,r,hx,hy⟩
  · exact fun _ _ _ _ _ hx _ ha _ => nc hx ha
  · rintro x y ⟨hn,r,hx,hy⟩ h
    obtain ⟨a,b,he,hc⟩ := (tile r).full _ _ hx hy hn (fun he => h (to_bundle hn he))
      (fun he => h (to_bundle hn.symm he).symm)
    exact ⟨a,b,to_bundle ((tile r).ends _ _ he).1 he,hc⟩
  · exact fun _ _ _ h => hr h
  · rintro x y h ⟨a,b,he,hc⟩
    obtain ⟨r,hx,hy,_⟩ := loc h
    have ha := P.separated r a b x y hx hy hc.symm
      (by rintro ⟨s,t,hst,hs⟩; exact hp _ _ _ _ he hst hs)
    exact nc hx ha.1 h (hr he) hc

/-- Embedding a subgraph of a triangulation preserves noncrossing when the coordinates
agree and the source is in general position. -/
theorem planar_map {G H : Graph I} (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    (h : H ≤ G) (f : Fin I.1 ↪ Fin J.1) (hc : ∀ x, pts J (f x) = pts I x) :
    Planar (pts J) (H.map f) := by
  intro a b x y hab hxy hcr
  obtain ⟨i,j,hij,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hab
  obtain ⟨k,l,hkl,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hxy
  exact ((isTriangulation_iff gp G).mp hg).1 _ _ _ _ (h hij) (h hkl)
    (by simpa only [Crosses, Orient, hc] using hcr)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
