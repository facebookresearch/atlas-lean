/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Wheel
import Mathlib.Tactic.FinCases

/-!
# Placing tiles on the integer grid

The pitch is 901 in template coordinates. A point of radius `r` stays at least
`r - 1` units back from the tile boundary. Consequently a contact across tiles
requires unit radii, facing boundary points and agreement of the transverse
coordinates. Excluding corners makes the outside neighbor unique.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

/-- Grid coordinates of a tile. -/
abbrev Cell := ℤ × ℤ

/-- A clockwise rotation by a number of quarter turns, with positive y south. -/
def turn : Fin 4 → Cell → Cell
  | 0, p => p
  | 1, p => (-p.2, p.1)
  | 2, p => (-p.1, -p.2)
  | 3, p => (p.2, -p.1)

/-- Unit vector facing north, east, south or west, in that order. -/
def step (d : Fin 4) : Cell := turn d (0, -1)

/-- Place one diamond at a cell with the indicated rotation. -/
def place (c : Cell) (d : Fin 4) (x : Diamond) : Diamond :=
  ⟨(901 * c.1 + (turn d x.pos).1, 901 * c.2 + (turn d x.pos).2), x.rad⟩

/-- Rotation and translation preserve Manhattan distances in template coordinates. -/
theorem dist_place (c : Cell) (d : Fin 4) (x y : Diamond) :
    rectilinearDist (place c d x).pos (place c d y).pos = rectilinearDist x.pos y.pos := by
  fin_cases d <;> simp [place, turn, rectilinearDist] <;> omega

/-- Placing all points in one cell with a fixed rotation preserves a wire. -/
theorem Wire.place_map {l : List Diamond} (h : Wire l) (c : Cell) (d : Fin 4) :
    Wire (l.map (place c d)) := by
  intro i j hi hj hij
  rw [List.length_map] at hi hj
  simp only [List.getElem_map, Diamond.Tight, Diamond.Far, dist_place]
  exact h i j hi hj hij

/-- A positive-radius diamond fits in the cell with clearance `rad - 1`
from every side. It does not occupy a corner. -/
def Fits (c : Cell) (x : Diamond) : Prop :=
  0 < x.rad ∧
    (x.pos.1 - 901 * c.1).natAbs + x.rad ≤ 451 ∧
    (x.pos.2 - 901 * c.2).natAbs + x.rad ≤ 451 ∧
    ((x.pos.1 - 901 * c.1).natAbs < 450 ∨ (x.pos.2 - 901 * c.2).natAbs < 450)

/-- Strict clearance: the diamond fits with at least one extra unit of margin. -/
def Inside (c : Cell) (x : Diamond) : Prop :=
  0 < x.rad ∧ (x.pos.1 - 901 * c.1).natAbs + x.rad ≤ 450 ∧
    (x.pos.2 - 901 * c.2).natAbs + x.rad ≤ 450

variable {c e f : Cell} {x y z : Diamond}

/-- Strict clearance implies the cell bounds and excludes the corners. -/
theorem Inside.fits (h : Inside c x) : Fits c x := by
  unfold Inside at h
  unfold Fits
  omega

/-- A positive-radius diamond has strict clearance after placement if each
absolute template coordinate plus the radius is at most 450. -/
theorem inside_place (c : Cell) (d : Fin 4) (hx : 0 < x.rad)
    (ha : x.pos.1.natAbs + x.rad ≤ 450) (hb : x.pos.2.natAbs + x.rad ≤ 450) :
    Inside c (place c d x) := by
  fin_cases d <;> simp [Inside, place, turn, hx, ha, hb]

/-- Every interior point of a checked route has strict clearance after placement. -/
theorem Route.inside {a : Route} (ha : a.check) (c : Cell) (d : Fin 4)
    (hx : x ∈ a.body.flatMap Run.points) : Inside c (place c d x) := by
  have ⟨hr, h₁, h₂⟩ := a.interior ha hx
  exact inside_place c d (by omega) (by omega) (by omega)

-- A change of cell in one coordinate already costs at least r + s - 1 in distance.
private theorem gap_axis (a b u v : ℤ) (r s : ℕ) (h : a ≠ b)
    (hu : (u - 901 * a).natAbs + r ≤ 451) (hv : (v - 901 * b).natAbs + s ≤ 451) :
    r + s ≤ (u - v).natAbs + 1 := by omega

/-- If diamonds fitting in different cells fail strict separation, both radii
are one and their template centers have Manhattan distance one. -/
theorem Fits.contact (hx : Fits c x) (hy : Fits e y) (hc : c ≠ e) (h : ¬x.Far y) :
    x.rad = 1 ∧ y.rad = 1 ∧ rectilinearDist x.pos y.pos = 1 := by
  have hs : x.rad + y.rad ≤ rectilinearDist x.pos y.pos + 1 := by
    unfold rectilinearDist
    by_cases he : c.1 = e.1
    · have := gap_axis _ _ _ _ _ _ (show c.2 ≠ e.2 from fun k => hc (Prod.ext he k))
        hx.2.2.1 hy.2.2.1
      omega
    · have := gap_axis _ _ _ _ _ _ he hx.2.1 hy.2.1
      omega
  have := hx.1
  have := hy.1
  unfold Diamond.Far at h
  omega

/-- The center of a fitting diamond determines its cell. -/
theorem Fits.cell_eq (hx : Fits c x) (hy : Fits e y) (h : x.pos = y.pos) : c = e := by
  by_contra hn
  have hf : ¬x.Far y := by simp [Diamond.Far, rectilinearDist, h]
  have hd := (hx.contact hy hn hf).2.2
  simp [rectilinearDist, h] at hd

/-- An interior diamond is strictly separated from every fitting diamond in
another cell. -/
theorem Inside.far (hx : Inside c x) (hy : Fits e y) (hc : c ≠ e) : x.Far y := by
  by_contra h
  have ⟨hr, hs, hd⟩ := hx.fits.contact hy hc h
  unfold rectilinearDist at hd
  unfold Inside at hx
  unfold Fits at hy
  rw [Ne, Prod.ext_iff] at hc
  omega

private theorem axis_exit (a b u v : ℤ) (h : a ≠ b)
    (hu : (u - 901 * a).natAbs ≤ 450) (hv : (v - 901 * b).natAbs ≤ 450)
    (hd : (u - v).natAbs ≤ 1) :
    (u - 901 * a).natAbs = 450 ∧ (u - v).natAbs = 1 ∧ v = u +
      (if u < 901 * a then -1 else 1) := by
  split <;> omega

/-- A fitting diamond has at most one possible neighbor outside its cell.
The other two diamonds need only fit and fail strict separation from it. -/
theorem Fits.unique (hx : Fits c x) (hy : Fits e y) (hz : Fits f z)
    (he : c ≠ e) (hf : c ≠ f) (h : ¬x.Far y) (k : ¬x.Far z) : y = z := by
  have ⟨hr, hs, hd⟩ := hx.contact hy he h
  have ⟨_, ht, hd'⟩ := hx.contact hz hf k
  unfold rectilinearDist at hd hd'
  have side := hx.2.2.2
  have diff (t : Cell) (v : Diamond) (hv : Fits t v) (hne : c ≠ t)
      (dist : (x.pos.1 - v.pos.1).natAbs + (x.pos.2 - v.pos.2).natAbs = 1) :
      v.pos = if (x.pos.1 - 901 * c.1).natAbs = 450 then
        (x.pos.1 + (if x.pos.1 < 901 * c.1 then -1 else 1), x.pos.2)
      else (x.pos.1, x.pos.2 + (if x.pos.2 < 901 * c.2 then -1 else 1)) := by
    unfold Fits at hv hx
    by_cases heq : c.1 = t.1
    · have heq' : c.2 ≠ t.2 := fun he' => hne (Prod.ext heq he')
      have ⟨ha, hb, he'⟩ := axis_exit _ _ x.pos.2 v.pos.2 heq' (by omega) (by omega) (by omega)
      rw [ite_eq_right (by omega)]
      exact Prod.ext (by dsimp; omega) he'
    · have ⟨ha, hb, he'⟩ := axis_exit _ _ x.pos.1 v.pos.1 heq (by omega) (by omega) (by omega)
      rw [ite_eq_left ha]
      exact Prod.ext he' (by dsimp; omega)
  have heq := (diff e y hy he hd).trans (diff f z hz hf hd').symm
  cases y
  cases z
  exact congrArg₂ Diamond.mk heq (hs.trans ht.symm)

/-- Lane `j` of an outward-facing bundle, in board coordinates. The ten
lanes used in the construction are numbered zero through nine clockwise. -/
def lane (c : Cell) (d : Fin 4) (j : ℕ) : Diamond :=
  place c d ⟨(6 * (j : ℤ) - 27, -450), 1⟩

/-- Boundary lanes zero through nine fit in their cell. -/
theorem lane_fits (c : Cell) (d : Fin 4) (j : ℕ) (h : j < 10) : Fits c (lane c d j) := by
  fin_cases d <;> simp [Fits, lane, turn, place] <;> omega

/-- Lanes on opposite faces of neighboring cells touch when their indices sum to nine. -/
theorem lane_seam (c : Cell) (d : Fin 4) (i j : ℕ) (h : i + j = 9) :
    (lane c d i).Tight (lane (c + step d) (d + 2) j) := by
  fin_cases d <;> norm_num [Diamond.Tight, rectilinearDist, lane, place, step, turn, Fin.reduceAdd]
    <;> omega

namespace Shape

/-- Direction of an occupied side after rotating the tile by `d` quarter turns. -/
def face (m : Shape) (d : Fin 4) (i : m.Arm) : Fin 4 :=
  if m.center i < 0 then d + 3 else if 0 < m.center i then d + 1 else d

/-- After placement the endpoint on a local arm agrees with the corresponding
lane on the rotated side. -/
theorem place_port (m : Shape) (c : Cell) (d : Fin 4) (i : m.Arm) (j : ℕ) :
    place c d (m.port i j) = lane c (m.face d i) j := by
  unfold port face
  split_ifs <;> fin_cases d <;> norm_num [lane, place, turn, Fin.reduceAdd]

/-- The heavy first point of every spoke has strict clearance after placement. -/
theorem spoke_inside (m : Shape) (c : Cell) (d : Fin 4) (i : m.Slot) (b : Bool) :
    Inside c (place c d (m.spoke i b).first) := by
  have he : (m.spoke i b).first.rad = 5 := rfl
  have ⟨h₁, h₂⟩ := (m.spoke_check i b).2
  exact inside_place c d (by omega) (by omega) (by omega)

end Shape

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
