/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Station
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Contours

/-!
# Placing the switch rectangles of a signal

The main switch spans twice as many columns as there are arms. In each
following gap put two additional switches of width one. Their bounding
boxes are exactly the reserved rectangles of the template. Each outlet
meets a contact of its exterior drawing one block to the north.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

/-- Placement of a switch rectangle in the unrotated tile. -/
structure Wheel where
  origin : Point
  width : ℕ

/-- Main switch followed by the pair in each clockwise gap. -/
def wheels (m : Shape) : List Wheel :=
  let cs := centers m
  ⟨(middle m, 210), 2 * cs.length⟩ ::
    (cs.zip (cs.drop 1 ++ [cs.getLastD 0 + 86])).flatMap fun z =>
      [⟨(z.1 + 25, 98), 1⟩, ⟨(z.2 - 27, 98), 1⟩]

namespace Wheel

variable (W : Wheel)

/-- Inclusive limits of the translated core. -/
def box : Box := ⟨W.origin + (-5 * (W.width : ℤ) - 2, -29),
  W.origin + (5 * (W.width : ℤ) + 4, 2 * (W.width : ℤ) + 2)⟩

/-- The first exterior point for a track leaving a core. -/
def mouth (j : Fin (2 * W.width)) : Point := W.origin + (Core.outlet j, -30)

theorem has (p : Point) : W.box.Has p ↔ Core.Inside W.width (p - W.origin) := by
  simp only [Box.Has, box, Core.Inside, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  omega

theorem boxes (m : Shape) : (wheels m).map box = cores m := by
  cases m <;> rfl

variable {W} {m : Shape} {p : Point}

theorem fits (h : W ∈ wheels m) : 1 ≤ W.width ∧ W.width ≤ 6 ∧
    ∀ j, W.mouth j ∈ (signalPairs m).map Prod.fst := by
  revert W
  cases m <;> decide +kernel

theorem unique {V : Wheel} (h : W ∈ wheels m) (g : V ∈ wheels m)
    (a : W.box.Has p) (b : V.box.Has p) : W = V := by
  have fit := fits_all m
  simp only [Tile.fits, Bool.and_eq_true] at fit
  have sep := fit.1.1.2
  rw [← boxes] at sep
  generalize wheels m = ws at sep h g
  induction ws with
  | nil => simp at h
  | cons t ts ih =>
    simp only [List.map_cons, disjoint, Bool.and_eq_true, List.all_eq_true,
      List.forall_mem_map] at sep
    rcases List.mem_cons.mp h with eq | ht <;> rcases List.mem_cons.mp g with he | gt
    · exact eq.trans he.symm
    · exact (Box.excludes (sep.1 _ gt) (eq ▸ a) b).elim
    · exact (Box.excludes (sep.1 _ ht) (he ▸ b) a).elim
    · exact ih sep.2 ht gt

theorem clear (h : W ∈ wheels m) (a : W.box.Has p) : square.Has p ∧ ¬Occupied m true p := by
  have fit := fits_all m
  simp only [Tile.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fit
  have mem : W.box ∈ cores m := by rw [← boxes]; exact List.mem_map.mpr ⟨_, h, rfl⟩
  constructor
  · have lim := fit.1.1.1 _ mem
    simp only [Box.Has, square] at a ⊢
    omega
  rintro ⟨r, hr, hp⟩
  exact Box.excludes ((fit.2 r hr).2 _ mem) hp a

theorem hole : Hole m true p ↔ ∃ W ∈ wheels m, Core.Inside W.width (p - W.origin) := by
  simp only [Hole, true_and, ← boxes]
  constructor
  · rintro ⟨b, hb, hp⟩
    obtain ⟨W, hw, rfl⟩ := List.mem_map.mp hb
    exact ⟨W, hw, (W.has p).mp hp⟩
  rintro ⟨W, h, hp⟩
  exact ⟨W.box, List.mem_map.mpr ⟨W, h, rfl⟩, (W.has p).mpr hp⟩

end Wheel

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile
