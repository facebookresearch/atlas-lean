/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ExteriorTracks

/-!
# Unused rays of an interior square

At each corner, two tracks go to vertices away from the square.
Together with the two sides of the square they use all four rays.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager StatMech.Onsager.BaseCase
open scoped Fin.CommRing

namespace Tracks

variable {m : Mesh} {q : Link → ℤ} {x y : ℕ} {l : List Foot} {f : ℤ × ℤ → ZMod 2}
  {g : Tracks m q}

/-- For a walk confined to a strictly interior square, the two rays
unused by the indicated sides at each corner see the origin's color
under a stable coloring. The corners run counterclockwise from the southwest. -/
theorem Confined.corners (h : g.Confined l x y) (hf : Stable l f)
    (hx : 0 < x) (hw : x + 1 < m.w) (hy : 0 < y) (hh : y + 1 < m.h) :
    let C := Outside l f (f (g.p (0,0)))
    C (g.p (x,y)) (g.first (north x y) + 2) (g.first (east x y)) ∧
    C (g.p (x+1,y)) (g.last (east x y)) (g.first (north (x+1) y)) ∧
    C (g.p (x+1,y+1)) (g.last (north (x+1) y)) (g.last (east x (y+1)) + 2) ∧
    C (g.p (x,y+1)) (g.first (east x (y+1)) + 2) (g.last (north x y) + 2) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  have west (b) (hb : b ≤ m.h) := h.negative hf hx hy (e := east x b)
    (Mesh.mem_east.mpr ⟨by omega, hb⟩) (by simp [east, Mesh.points]; omega)
    (by simp [Away, east])
  have south (a) (ha : a ≤ m.w) := h.negative hf hx hy (e := north a y)
    (Mesh.mem_north.mpr ⟨ha, by omega⟩) (by simp [north, Mesh.points]; omega)
    (by simp [Away, north])
  have right (b) (hb : b ≤ m.h) := h.positive hf hx hy (e := east (x+2) b)
    (Mesh.mem_east.mpr ⟨hw, hb⟩) (by simp [tip, east, Mesh.points]; omega)
    (by simp [Away, tip, east])
  have up (a) (ha : a ≤ m.w) := h.positive hf hx hy (e := north a (y+2))
    (Mesh.mem_north.mpr ⟨ha, hh⟩) (by simp [tip, north, Mesh.points]; omega)
    (by simp [Away, tip, north])
  have flip : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  dsimp only [Outside]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk hk'
    rw [flip] at hk
    rcases g.fan hx (by omega) hy (by omega) k with rfl | rfl | rfl | rfl
    · contradiction
    · contradiction
    · exact west (y+1) (by omega)
    · exact south (x+1) (by omega)
  · intro k hk hk'
    rcases g.fan (by omega) hw hy (by omega) k with rfl | rfl | he | rfl
    · exact right (y+1) (by omega)
    · contradiction
    · exact (hk he).elim
    · exact south (x+2) hw.le
  · intro k hk hk'
    rcases g.fan (by omega) hw (by omega) hh k with rfl | rfl | he | he
    · exact right (y+2) hh.le
    · exact up (x+2) hw.le
    · exact (hk' he).elim
    · exact (hk he).elim
  · intro k hk hk'
    rw [flip] at hk
    rcases g.fan hx (by omega) (by omega) hh k with rfl | rfl | rfl | he
    · contradiction
    · exact up (x+1) (by omega)
    · exact west (y+2) hh.le
    · exact (hk' he).elim

end Tracks

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
