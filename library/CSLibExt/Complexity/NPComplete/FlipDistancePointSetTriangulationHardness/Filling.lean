/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Separation

/-!
# Filling the full point set

A cap uses one threshold and a lens uses one bit. The same interface works before
opening a cap, during rotations, and with one exposed hub in the smaller point set.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {n : ℕ} {t : Coeff n} {I : Instance} {w : Option (Fin n)}

/-- The first threshold, giving the unrotated fan both with and without an exposed hub. -/
def initial (n : ℕ) : Pos n := ⟨2, by have := depth_pos n; omega⟩

namespace Model

variable (M : Model t I) (w : Option (Fin n)) (q : Fin n → Pos n) (b : Slot n → Bool)

/-- The directed tiling of each local region. -/
def piece : Zone n → Fin I.1 → Fin I.1 → Prop
  | .inl u => Fan (M.atCap u) (start w u).val (q u).val
  | .inr e => M.filled e (b e)

/-- The graph of all the local pieces. -/
def inside := bundle (M.piece w q b)

/-- Replace all same-region edges of an ambient graph by the local pieces. -/
def draw (G : Graph I) : Graph I where
  Adj x y := (M.inside w q b).Adj x y ∨
    (G.Adj x y ∧ ¬ ∃ r, x ∈ M.region w r ∧ y ∈ M.region w r)
  symm := by
    constructor
    rintro x y (h | ⟨h,hn⟩)
    · exact .inl h.symm
    · exact .inr ⟨h.symm,by rintro ⟨r,hy,hx⟩; exact hn ⟨r,hx,hy⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.1.ne rfl)⟩

/-- The directed pieces are tilings in clean coordinates and general position. -/
theorem tiled (ht : Clean t) (gp : GeneralPosition (pts I)) (r : Zone n) :
    Tiling (pts I) (M.region w r) (M.piece w q b r) := by
  cases r with
  | inl u => exact (M.cap_arc gp u).fan _ _ (q u).isLt
  | inr e => exact M.tiling e _ ht gp

/-- Every wall is part of the local pieces, for every threshold and bit vector. -/
theorem keep_walls : M.walls w ≤ M.inside w q b := by
  have keep {r x y} (h : M.sideEdge w r x y) : (M.inside w q b).Adj x y := by
    have hn := M.side_ne w h
    cases r with
    | inl u =>
      obtain ⟨rfl,rfl⟩ := h
      apply to_bundle (r := Sum.inl u) hn
      exact ⟨start w u,lastPos n,⟨le_rfl,start_lt w u,.inr (.inl ⟨rfl,Fin.le_last _⟩)⟩,rfl,rfl⟩
    | inr e =>
      rcases M.rim_filled e (b e) h with he | he
      · exact to_bundle (E := M.piece w q b) (r := .inr e) hn he
      · exact (to_bundle (E := M.piece w q b) (r := .inr e) hn.symm he).symm
  intro x y h
  obtain ⟨r,h|h⟩ := from_bundle h
  · exact keep h
  · exact (keep h).symm

end Model

namespace Core

variable {M : Model t I} (C : Core M w) (ht : Clean t) (q : Fin n → Pos n) (b : Slot n → Bool)
  {G : Graph C.small}

/-- For clean coefficients the pieces give a filling whenever a core triangulation
contains the rim. -/
theorem filling (hg : IsTriangulation C.small G) (hr : C.rim ≤ G) :
    (C.partition ht).Filling (M.inside w q b) := by
  have gp := M.gp ht C.three_full
  apply (C.partition ht).combine (E := M.piece w q b) (M.disjoint w) (M.tiled w q b ht gp)
  · change C.rim.map C.embed ≤ M.inside w q b
    rw [C.map_rim]
    exact M.keep_walls w q b
  · exact planar_map (C.gp gp) hg hr C.embed C.coords

/-- Drawing the pieces over a mapped core graph is the partition expansion. -/
theorem expand_eq (G : Graph C.small) :
    (C.partition ht).expand (M.inside w q b) G = M.draw w q b (G.map C.embed) := by
  ext x y
  change ((M.inside w q b).Adj x y ∨ (G.map C.embed).Adj x y ∧
    ¬ (x ≠ y ∧ ∃ r, x ∈ M.region w r ∧ y ∈ M.region w r)) ↔
    ((M.inside w q b).Adj x y ∨ (G.map C.embed).Adj x y ∧
    ¬ ∃ r, x ∈ M.region w r ∧ y ∈ M.region w r)
  refine or_congr Iff.rfl ⟨fun h => ⟨h.1,fun he => h.2 ⟨h.1.ne,he⟩⟩,
    fun h => ⟨h.1,fun he => h.2 he.2⟩⟩

include ht in
/-- In clean coordinates, drawing the pieces over a core triangulation containing the
walls gives a triangulation of the full point set. -/
theorem triangulation (hg : IsTriangulation C.small G) (hr : C.rim ≤ G) :
    IsTriangulation I (M.draw w q b (G.map C.embed)) := by
  have gp := M.gp ht C.three_full
  rw [← C.expand_eq ht]
  exact (C.partition ht).triangulate (C.gp gp) gp (C.filling ht q b hg hr) hg hr

end Core

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
