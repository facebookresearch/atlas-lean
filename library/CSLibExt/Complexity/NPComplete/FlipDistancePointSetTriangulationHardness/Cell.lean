/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Core

/-!
# Regions and rim edges for one exposed hub or none

The cap suffix starts at its hub if that hub is exposed and at its right neighbor
otherwise. Lens regions and their four boundary edges do not depend on the exposure.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

/-- One local region for each cap and each lens. -/
abbrev Zone (n : ℕ) := Fin n ⊕ Slot n

variable {n : ℕ} {t : Coeff n} {I : Instance} {w : Option (Fin n)}

/-- The first vertex of the cap suffix after choosing the optional exposure. -/
def start (w : Option (Fin n)) (u : Fin n) : Pos n := if w = some u then 1 else 0

/-- The cap suffix always contains at least two vertices. -/
theorem start_lt (w : Option (Fin n)) (u : Fin n) : start w u < lastPos n := by
  have := depth_pos n
  unfold start lastPos
  split <;> simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_last] <;> omega

namespace Model

variable (M : Model t I) (w : Option (Fin n))

/-- The cap suffix or the whole lens, as a set of numbered vertices. -/
def region : Zone n → Set (Fin I.1)
  | .inl u => M.pocket u (start w u)
  | .inr e => M.chain e

/-- Directed sides of the regions that must be kept in the core. -/
def sideEdge : Zone n → Fin I.1 → Fin I.1 → Prop
  | .inl u => fun x y => x = M.atCap u (start w u) ∧ y = M.atCap u (lastPos n)
  | .inr e => M.Rim e

/-- The boundary graph, before restriction to the core. -/
def walls := bundle (M.sideEdge w)

/-- The regions are pairwise disjoint. -/
theorem disjoint (r s : Zone n) (x : Fin I.1) (hr : x ∈ M.region w r) (hs : x ∈ M.region w s) :
    r = s := by
  cases r with
  | inl u =>
    obtain ⟨i,_,rfl⟩ := hr
    cases s with
    | inl v =>
      obtain ⟨j,_,h⟩ := hs
      exact congrArg Sum.inl (tip_eq.mp (M.idx.injective h)).1
    | inr e =>
      obtain ⟨r,j,h⟩ := M.chain_cases e hs
      simp [atCap,atStep,tip,rowPt] at h
  | inr e =>
    obtain ⟨r,i,rfl⟩ := M.chain_cases e hr
    cases s with
    | inl v =>
      obtain ⟨j,_,h⟩ := hs
      simp [atCap,atStep,tip,rowPt] at h
    | inr f =>
      change mark (M.idx.symm (M.atStep e r i)) = .inr f at hs
      rw [atStep, M.idx.symm_apply_apply] at hs
      exact congrArg Sum.inr (Sum.inr.inj hs)

/-- Each directed side has two distinct endpoints. -/
theorem side_ne {r : Zone n} {x y : Fin I.1} (h : M.sideEdge w r x y) : x ≠ y := by
  cases r with
  | inl u =>
    obtain ⟨rfl,rfl⟩ := h
    exact fun he => (start_lt w u).ne (tip_eq.mp (M.idx.injective he)).2
  | inr e => exact ((M.fence e).ends x y h).1

end Model

namespace Core

variable {M : Model t I} (C : Core M w)

/-- The graph on the retained vertices obtained by restricting the walls. -/
def rim := (M.walls w).comap C.embed

/-- Every endpoint of a wall is retained. -/
theorem side_in {r : Zone n} {x y : Fin I.1} (h : M.sideEdge w r x y) :
    x ∈ Set.range C.embed ∧ y ∈ Set.range C.embed := by
  cases r with
  | inl u =>
    obtain ⟨rfl,rfl⟩ := h
    rw [Model.atCap,Model.atCap,C.image,C.image,keep_tip,keep_tip]
    exact ⟨by unfold start; split <;> simp_all, .inr (.inl rfl)⟩
  | inr e =>
    have mem (r s) : M.idx (corner e r s) ∈ Set.range C.embed :=
      (C.image _).mpr (.inr ⟨e,r,s,rfl⟩)
    rcases h with ⟨r,rfl,rfl⟩ | ⟨s,rfl,rfl⟩ <;> exact ⟨mem _ _,mem _ _⟩

/-- Restriction to the core and re-embedding leaves all walls intact. -/
theorem map_rim : C.rim.map C.embed = M.walls w := by
  refine le_antisymm (SimpleGraph.map_comap_le _ _) ?_
  intro x y h
  have hv : x ∈ Set.range C.embed ∧ y ∈ Set.range C.embed := by
    obtain ⟨r,he|he⟩ := from_bundle h
    · exact C.side_in he
    · exact (C.side_in he).symm
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hv
  exact (SimpleGraph.map_adj _ _ _ _).mpr ⟨a,b,h,rfl,rfl⟩

end Core

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
