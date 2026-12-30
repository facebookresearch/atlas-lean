/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Descent
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Replacing the interiors of protected regions

A region contains a set of vertices of the full instance. Vertices omitted from the
small instance occur inside regions. The two separation conditions concern only chords:
an escaping edge from a new vertex must cross a rim, and a chord crossing an internal
chord must itself be internal or cross a rim. Neither condition refers to a flip walk.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Internal.Diameter

/-- A segment cut by an edge of a graph. -/
def CutBy {I : Instance} (K : Graph I) (a b : Fin I.1) :=
  ∃ x y, K.Adj x y ∧ Crosses (pts I) a b x y

/-- The embedding of a core into a larger point set, protected edges and separated
regions. Each noncore vertex belongs to a region and cannot be joined outside it without
crossing a protected edge. A chord that crosses an internal chord of a region must be
internal to the same region or cross a protected edge. -/
structure Partition (I J : Instance) (ι : Type) where
  embed : Fin I.1 ↪ Fin J.1
  coords : ∀ a, pts J (embed a) = pts I a
  rim : Graph I
  cell : ι → Set (Fin J.1)
  enclosed : ∀ x, x ∉ Set.range embed →
    ∃ r, x ∈ cell r ∧ ∀ y, y ∉ cell r → CutBy (I := J) (rim.map embed) x y
  separated : ∀ r x y a b, a ∈ cell r → b ∈ cell r → Crosses (pts J) x y a b →
    ¬ CutBy (I := J) (rim.map embed) x y → x ∈ cell r ∧ y ∈ cell r

namespace Partition

variable {I J : Instance} {ι : Type} (P : Partition I J ι)

/-- Edges whose two endpoints belong to the same region. -/
def hidden : Graph J where
  Adj x y := x ≠ y ∧ ∃ r, x ∈ P.cell r ∧ y ∈ P.cell r
  symm := ⟨by rintro x y ⟨hne,r,hx,hy⟩; exact ⟨hne.symm,r,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A filling consists of internal edges, is noncrossing within each region, and blocks
every missing internal edge. Every protected edge hidden in a region must be present,
and a filling edge may not cross a protected edge. -/
structure Filling (F : Graph J) : Prop where
  inside : F ≤ P.hidden
  planar : ∀ r x y a b, x ∈ P.cell r → y ∈ P.cell r → a ∈ P.cell r → b ∈ P.cell r →
    F.Adj x y → F.Adj a b → ¬ Crosses (pts J) x y a b
  complete : ∀ x y, P.hidden.Adj x y → ¬ F.Adj x y → CutBy (I := J) F x y
  keeps : ∀ x y, P.hidden.Adj x y → (P.rim.map P.embed).Adj x y → F.Adj x y
  avoids : ∀ x y, F.Adj x y → ¬ CutBy (I := J) (P.rim.map P.embed) x y

/-- Embed the core graph, dropping every internal edge and installing the filling. -/
def expand (F : Graph J) (G : Graph I) := F ⊔ (G.map P.embed \ P.hidden)

variable {P} {F : Graph J} {G H : Graph I}

private theorem crosses_map {a b c d : Fin I.1} :
    Crosses (pts J) (P.embed a) (P.embed b) (P.embed c) (P.embed d) ↔
      Crosses (pts I) a b c d := by
  simp only [Crosses, Orient, P.coords]

private theorem map_planar (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    {x y a b : Fin J.1} (hx : (G.map P.embed).Adj x y) (ha : (G.map P.embed).Adj a b) :
    ¬ Crosses (pts J) x y a b := by
  obtain ⟨u,v,hu,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hx
  obtain ⟨s,t,hs,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp ha
  rw [crosses_map]
  exact ((isTriangulation_iff gp G).mp hg).1 _ _ _ _ hu hs

private theorem rim_le (hf : P.Filling F) (hr : P.rim ≤ G) :
    P.rim.map P.embed ≤ P.expand F G := by
  intro x y h
  by_cases he : P.hidden.Adj x y
  · exact .inl (hf.keeps _ _ he h)
  · exact .inr ⟨SimpleGraph.map_monotone _ hr h, he⟩

private theorem outside {x y : Fin J.1} (hne : x ≠ y) (ho : ¬ P.hidden.Adj x y)
    (hn : ¬ CutBy (I := J) (P.rim.map P.embed) x y) : x ∈ Set.range P.embed := by
  by_contra hx
  obtain ⟨r, hr, h⟩ := P.enclosed x hx
  exact hn (h y fun hy => ho ⟨hne, r, hr, hy⟩)

private theorem separate {x y a b : Fin J.1} (hne : x ≠ y) (ho : ¬ P.hidden.Adj x y)
    (hn : ¬ CutBy (I := J) (P.rim.map P.embed) x y) (hi : P.hidden.Adj a b) :
    ¬ Crosses (pts J) x y a b := by
  intro hc
  obtain ⟨_,r,ha,hb⟩ := hi
  exact ho ⟨hne, r, P.separated _ _ _ _ _ ha hb hc hn⟩

/-- Substituting a filling in an arbitrary core triangulation containing the protected
edges gives a triangulation of the full point set, assuming general position in both. -/
theorem triangulate (gp : GeneralPosition (pts I)) (gq : GeneralPosition (pts J))
    (hf : P.Filling F) (hg : IsTriangulation I G) (hr : P.rim ≤ G) :
    IsTriangulation J (P.expand F G) := by
  have hn {x y} (he : (G.map P.embed).Adj x y) : ¬ CutBy (I := J) (P.rim.map P.embed) x y := by
    rintro ⟨u, v, huv, hc⟩
    exact map_planar gp hg he (SimpleGraph.map_monotone _ hr huv) hc
  apply (isTriangulation_iff gq _).mpr
  constructor
  · intro x y a b hxy hab hc
    rcases hxy with hxy | ⟨hxy, ho⟩ <;> rcases hab with hab | ⟨hab, he⟩
    · obtain ⟨_, r, ha, hb⟩ := hf.inside hab
      obtain ⟨hx, hy⟩ := P.separated _ _ _ _ _ ha hb hc (hf.avoids _ _ hxy)
      exact hf.planar _ _ _ _ _ hx hy ha hb hxy hab hc
    · exact separate hab.ne he (hn hab) (hf.inside hxy) hc.symm
    · exact separate hxy.ne ho (hn hxy) (hf.inside hab) hc
    · exact map_planar gp hg hxy hab hc
  · intro x y hne hmiss
    by_contra hnone
    have hrim : ¬ CutBy (I := J) (P.rim.map P.embed) x y := by
      rintro ⟨a,b,ha,hc⟩
      exact hnone ⟨a,b,rim_le hf hr ha,hc⟩
    have ho : ¬ P.hidden.Adj x y := by
      intro h
      obtain ⟨a,b,ha,hc⟩ := hf.complete _ _ h (fun hxy => hmiss (.inl hxy))
      exact hnone ⟨a,b,.inl ha,hc⟩
    obtain ⟨u, rfl⟩ := outside hne ho hrim
    obtain ⟨v, rfl⟩ := outside hne.symm (fun h => ho h.symm) (by
      rintro ⟨a,b,ha,hc⟩; exact hrim ⟨a,b,ha,hc.swap_left⟩)
    have hne' : u ≠ v := fun h => hne (congrArg P.embed h)
    have hmiss' : ¬ G.Adj u v := fun h => hmiss (.inr ⟨SimpleGraph.map_adj_apply.mpr h, ho⟩)
    obtain ⟨a,b,he,hc⟩ := ((isTriangulation_iff gp G).mp hg).2 _ _ hne' hmiss'
    have hcross := (crosses_map (P := P)).mpr hc
    exact hnone ⟨_, _, .inr ⟨SimpleGraph.map_adj_apply.mpr he,
      fun hi => separate hne ho hrim hi hcross⟩, hcross⟩

end Partition

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
