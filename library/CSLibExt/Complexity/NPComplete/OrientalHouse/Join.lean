/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Edges

/-!
# Separation at the joins of the rectangular array

Each unit join can touch only the aligned end segments of its two
panels. Distinct joins are disjoint, so any point at a join still has an
unused side. At all other points the spare side of the containing panel
is unchanged.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Crossing

variable {P : Plan} {r s : Tile.Run}

private theorem separate (a : P.Join r) (b : P.Join s) (ne : r ≠ s) : r.box.apart s.box := by
  obtain ⟨i, j, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := a <;>
    obtain ⟨k, l, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := b
  all_goals
    by_cases h : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h
      first | exact (ne rfl).elim | simp [Box.apart, Tile.Run.box, east, south, origin]; omega
    simp [Box.apart, Tile.Run.box, east, south, origin]
    omega

private theorem horizontal (hr : r.a.2 = r.b.2) (hs : s.a.2 = s.b.2)
    (le : r.box.hi.1 ≤ s.box.lo.1) : r.compatible s := by
  simp [Tile.Run.compatible, Box.apart, Tile.Run.box, Prod.ext_iff] at le ⊢
  omega

/-- A panel run near a join has to approach it straight on. -/
theorem aligned (a : P.Local r) (b : P.Join s) (near : r.box.apart s.box = false) :
    (r.a.2 = r.b.2 ∧ s.a.2 = s.b.2 ∧
      (r.box.hi.1 ≤ s.box.lo.1 ∨ s.box.hi.1 ≤ r.box.lo.1)) ∨
    (r.a.1 = r.b.1 ∧ s.a.1 = s.b.1 ∧
      (r.box.hi.2 ≤ s.box.lo.2 ∨ s.box.hi.2 ≤ r.box.lo.2)) := by
  obtain ⟨i, j, -, -, hr⟩ := a
  have h := limits hr
  obtain ⟨k, l, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := b
  · left
    simp [Box.apart, Tile.Run.box, east, origin] at near ⊢
    simp only [Tile.Run.box] at h
    omega
  · right
    simp [Box.apart, Tile.Run.box, south, origin] at near ⊢
    simp only [Tile.Run.box] at h
    omega

/-- Distinct segments in the full array intersect only in a shared endpoint. -/
theorem apart (x y : P.Edge) (ne : x ≠ y) : x.val.compatible y.val := by
  have same {r s} (a : P.Local r) (b : P.Join s) : r.compatible s := by
    cases h : r.box.apart s.box with
    | true => simp [Tile.Run.compatible, h]
    | false =>
      rcases aligned a b h with ⟨hr, hs, le | le⟩ | ⟨hr, hs, le | le⟩
      · exact horizontal hr hs le
      · exact Tile.Run.swap (horizontal hs hr le)
      · exact Tile.Run.vertical hr hs le
      · exact Tile.Run.swap (Tile.Run.vertical hs hr le)
  have diff : x.val ≠ y.val := fun he => ne (Subtype.ext he)
  rcases x.property with a | a <;> rcases y.property with b | b
  · obtain ⟨i, j, -, -, hr⟩ := a
    obtain ⟨k, l, -, -, hs⟩ := b
    by_cases eq : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := eq
      exact ((panel_clean _).1.shifted _).apart _ hr _ hs diff
    have h := limits hr
    have g := limits hs
    apply Bool.or_eq_true_iff.mpr
    left
    simp [Box.apart]
    omega
  · exact same a b
  · exact Tile.Run.swap (same b a)
  · exact Bool.or_eq_true_iff.mpr (.inl (separate a b diff))

/-- Every point has a direction unused by all incident segments. -/
theorem spare (P : Plan) (p : Point) : ∃ d, ∀ x : P.Edge, Tile.Run.Free p d x.val := by
  have unused (t : Tile.Run) (h : ¬t.End p) (d) : t.Free p d :=
    ⟨fun e => (h (.inl e.symm)).elim, fun e => (h (.inr e.symm)).elim⟩
  by_cases contact : ∃ s, P.Join s ∧ s.End p
  · obtain ⟨s, hs, he⟩ := contact
    let d : Fin 4 := if s.a.2 = s.b.2 then 0 else 1
    refine ⟨d, fun x => ?_⟩
    by_cases hx : x.val.End p
    · have near : x.val.box.apart s.box = false := Bool.eq_false_iff.mpr fun h =>
        Box.excludes h (Tile.Run.end_mem hx) (Tile.Run.end_mem he)
      have dirs : (d = 0 ∧ x.val.a.2 = x.val.b.2) ∨ (d = 1 ∧ x.val.a.1 = x.val.b.1) := by
        have ax := axial (P := P) ⟨s, .inr hs⟩
        simp [Tile.Run.axial] at ax
        rcases x.property with a | a
        · have h := aligned a hs near
          unfold d
          split <;> grind
        have eq : x.val = s := by
          by_contra ne
          rw [separate a hs ne] at near
          contradiction
        rw [eq]
        unfold d
        split <;> grind
      rcases dirs with ⟨hd, h⟩ | ⟨hd, h⟩ <;> rw [hd] <;> constructor <;>
        rintro rfl <;> simp only [heading, h, lt_self_iff_false, ite_false] <;>
        split_ifs <;> decide
    exact unused _ hx d
  obtain ⟨d, hd⟩ := ((panel_clean (Logic.maskAt P.cols P.bits (owner p).1 (owner p).2)).1.shifted
    (origin (owner p).1 (owner p).2)).gap p
  refine ⟨d, fun x => ?_⟩
  by_cases h : x.val.End p
  · rcases x.property with ⟨i, j, -, -, hr⟩ | join
    · have eq := belongs hr (Tile.Run.end_mem h)
      rw [eq] at hd
      exact hd _ hr
    exact (contact ⟨_, join, h⟩).elim
  exact unused _ h _

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
