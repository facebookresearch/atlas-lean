/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Cell

/-!
# The cap and lens partition

For clean coefficients, a segment from a discarded vertex to a point outside its region
must cross a wall. The same holds for a segment from outside crossing an internal chord.
These properties give
the partition required to lift a descent through the core.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core

open Internal.Geometry

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {w : Option (Fin n)}
  (C : Core M w)

private theorem cut {r : Zone n} {x y a b : Fin I.1} (he : M.sideEdge w r a b)
    (h : Crosses (pts I) x y a b) : CutBy (I := I) (C.rim.map C.embed) x y := by
  rw [C.map_rim]
  exact ⟨a,b,to_bundle (M.side_ne w he) he,h⟩

/-- In a clean configuration every discarded vertex belongs to a region from which it
can only reach an outside vertex by crossing a core wall. -/
theorem enclosed (ht : Clean t) (x : Fin I.1) (hx : x ∉ Set.range C.embed) :
    ∃ r, x ∈ M.region w r ∧ ∀ y, y ∉ M.region w r →
      CutBy (I := I) (C.rim.map C.embed) x y := by
  obtain ⟨p,rfl⟩ := M.idx.surjective x
  rw [C.image] at hx
  rcases p with a | ⟨e,r,i⟩
  · obtain ⟨i,hi⟩ := in_cap a
    let u := a.1
    rw [hi, keep_tip] at hx
    have hl : start w u < i := by
      have hi₀ : i ≠ 0 := fun he => hx (.inl he)
      have hi₁ : w = some u → i ≠ 1 := fun h he => hx (.inr (.inr ⟨h,he⟩))
      have h₀ : i.val ≠ 0 := fun h => hi₀ (Fin.ext h)
      unfold start
      split
      · rename_i he
        have h₁ : i.val ≠ 1 := fun h => hi₁ he (Fin.ext h)
        change 1 < i.val
        omega
      · exact lt_of_le_of_ne (Fin.zero_le _) hi₀.symm
    have hr : i < lastPos n := Fin.lt_last_iff_ne_last.mpr fun h => hx (.inr (.inl h))
    rw [hi]
    refine ⟨.inl u,⟨i,hl.le,rfl⟩,?_⟩
    intro y hy
    exact C.cut (r := .inl u) ⟨rfl,rfl⟩ (M.pocket_escape u (M.gp ht C.three_full) hl hr hy)
  · have h : ¬ Corner e (rowPt e r i) := fun h => hx (.inr ⟨e,h⟩)
    refine ⟨.inr e,M.mem_chain e r i,?_⟩
    intro y hy
    obtain ⟨q,rfl⟩ := M.idx.surjective y
    change ¬ mark (M.idx.symm (M.idx q)) = .inr e at hy
    rw [M.idx.symm_apply_apply] at hy
    obtain ⟨a,b,he,hc⟩ := M.leave ht C.three_full rfl h hy
    exact C.cut (r := .inr e) he hc

/-- In a clean configuration an edge beginning outside a region and crossing one of
its internal chords crosses a core wall. -/
theorem guard (ht : Clean t) (r : Zone n) (x y a b : Fin I.1)
    (ha : a ∈ M.region w r) (hb : b ∈ M.region w r) (h : Crosses (pts I) x y a b)
    (hx : x ∉ M.region w r) : CutBy (I := I) (C.rim.map C.embed) x y := by
  cases r with
  | inl u =>
    exact C.cut (r := .inl u) ⟨rfl,rfl⟩ (M.pocket_blocked u (M.gp ht C.three_full)
      (d := start w u) hx ha hb h)
  | inr e =>
    obtain ⟨p,rfl⟩ := M.idx.surjective x
    obtain ⟨q,rfl⟩ := M.idx.surjective a
    obtain ⟨z,rfl⟩ := M.idx.surjective b
    simp only [Model.region, Model.chain, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hx ha hb
    obtain ⟨i,j,hr,hc⟩ := M.blocked ht C.three_full hx ha hb h
    exact C.cut (r := .inr e) hr hc

/-- The cap suffixes and lens rectangles give a separated partition of the numbered
instance about any core, for clean coefficients. -/
def partition (ht : Clean t) : Partition C.small I (Zone n) where
  embed := C.embed
  coords := C.coords
  rim := C.rim
  cell := M.region w
  enclosed := C.enclosed ht
  separated := by
    intro r x y a b ha hb h hn
    constructor
    · exact by_contra fun hx => hn (C.guard ht r x y a b ha hb h hx)
    · by_contra hy
      obtain ⟨i,j,he,hc⟩ := C.guard ht r y x a b ha hb h.swap_left hy
      exact hn ⟨i,j,he,hc.swap_left⟩

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core
