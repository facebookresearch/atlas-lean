/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanDefs
import Mathlib.Data.List.OfFn

/-!
# Checking rectilinear paths by straight runs

Coordinates in a template are half the final coordinates. A run lists every lattice
point from one endpoint to the other. To check a path we compare bounding intervals
of runs. For consecutive runs we also check the two boxes obtained by removing the
endpoints at their junction. This excludes a second contact even along parallel runs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

/-- A point in template coordinates, with a natural radius in the doubled coordinates. -/
structure Diamond where
  /-- The center before doubling. -/
  pos : ℤ × ℤ
  /-- The radius after doubling. -/
  rad : ℕ
  deriving DecidableEq

/-- Two centers are at exactly the sum of their radii after doubling. -/
abbrev Diamond.Tight (x y : Diamond) : Prop :=
  2 * rectilinearDist x.pos y.pos = x.rad + y.rad

/-- Two centers are strictly farther apart than the sum of their radii after doubling. -/
abbrev Diamond.Far (x y : Diamond) : Prop :=
  x.rad + y.rad < 2 * rectilinearDist x.pos y.pos

/-- Along a path, consecutive indices give tight contacts. All other pairs of
different indices are strictly separated. -/
def Wire (l : List Diamond) : Prop :=
  ∀ i j (hi : i < l.length) (hj : j < l.length), i < j →
    if j = i + 1 then l[i].Tight l[j] else l[i].Far l[j]

/-- An ordered pair of lattice points with a common radius for the run between them.
The check for an axis-aligned run is separate. -/
structure Run where
  /-- Initial center. -/
  start : ℤ × ℤ
  /-- Final center, included in the run. -/
  stop : ℤ × ℤ
  /-- Radius in doubled coordinates. -/
  rad : ℕ
  deriving DecidableEq

namespace Run

/-- A run must be horizontal or vertical. Points on nonsingleton runs must have
radius one. A singleton can also have radius five. -/
def valid (r : Run) : Bool :=
  (r.start.1 == r.stop.1 || r.start.2 == r.stop.2) &&
    (r.rad == 1 || (r.rad == 5 && r.start == r.stop))

/-- The position after moving `n` integer steps from `a` in the direction of `b`,
without stopping at `b`. If `a = b`, the position stays at `a`. -/
def along (a b : ℤ) (n : ℕ) : ℤ :=
  if a = b then a else if a < b then a + n else a - n

/-- Move `n` unit steps from `a` toward `b` on each coordinate that differs.
This continues past `b` for step counts greater than a nonzero coordinate difference. -/
def advance (a b : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  (along a.1 b.1 n, along a.2 b.2 n)

/-- Sample a run at offsets from zero through the Manhattan distance between
its endpoints, with the common radius. For a valid run these are its lattice points. -/
def points (r : Run) : List Diamond :=
  List.ofFn fun i : Fin (rectilinearDist r.start r.stop + 1) =>
    ⟨advance r.start r.stop i.val, r.rad⟩

/-- Minimum distance between the closed intervals with unordered endpoint pairs
`a, b` and `c, d`. Overlapping intervals have gap zero. -/
def gap (a b c d : ℤ) : ℕ :=
  (max (min a b - max c d) (min c d - max a b)).toNat

/-- The sum of the radii is strictly less than twice the minimum Manhattan
distance between the two closed bounding boxes. -/
def apart (r s : Run) : Bool :=
  decide (r.rad + s.rad < 2 * (gap r.start.1 r.stop.1 s.start.1 s.stop.1 +
    gap r.start.2 r.stop.2 s.start.2 s.stop.2))

/-- The final point of `r` touches the initial point of `s`. For each nonsingleton
run, deleting its touching endpoint must leave a box strictly separated from the
whole other run. -/
def link (r s : Run) : Bool :=
  decide (Diamond.Tight ⟨r.stop, r.rad⟩ ⟨s.start, s.rad⟩) &&
    (r.start == r.stop || apart {r with stop := advance r.stop r.start 1} s) &&
    (s.start == s.stop || apart r {s with start := advance s.start s.stop 1})

/-- A diamond has the run's radius and its center lies in the closed bounding box. -/
def Contains (r : Run) (x : Diamond) : Prop :=
  x.rad = r.rad ∧
    (min r.start.1 r.stop.1 ≤ x.pos.1 ∧ x.pos.1 ≤ max r.start.1 r.stop.1) ∧
    (min r.start.2 r.stop.2 ≤ x.pos.2 ∧ x.pos.2 ≤ max r.start.2 r.stop.2)

variable {r s : Run} {x y : Diamond}

private theorem gap_le (a b c d x y : ℤ) (hx : min a b ≤ x ∧ x ≤ max a b)
    (hy : min c d ≤ y ∧ y ≤ max c d) : gap a b c d ≤ (x - y).natAbs := by
  unfold gap
  omega

/-- Strict separation of boxes implies strict separation of any two diamonds
of the corresponding radii with centers in those boxes. -/
theorem far_of_apart (h : r.apart s) (hx : r.Contains x) (hy : s.Contains y) : x.Far y := by
  simp only [apart, decide_eq_true_eq] at h
  unfold Diamond.Far rectilinearDist
  rw [hx.1, hy.1]
  exact h.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add
    (gap_le _ _ _ _ _ _ hx.2.1 hy.2.1) (gap_le _ _ _ _ _ _ hx.2.2 hy.2.2)))

private theorem inside_along (a b : ℤ) (n k : ℕ) (h : a = b ∨ k = (a - b).natAbs)
    (hn : n ≤ k) :
    (min a b ≤ along a b n ∧ along a b n ≤ max a b) ∧
    (n < k → min a (along b a 1) ≤ along a b n ∧ along a b n ≤ max a (along b a 1)) ∧
    (0 < n → min (along a b 1) b ≤ along a b n ∧ along a b n ≤ max (along a b 1) b) ∧
    (n = 0 → along a b n = a) ∧ (n = k → along a b n = b) := by
  unfold along
  split_ifs <;> omega

private theorem at_index (hr : r.valid) (i : ℕ) (hi : i < r.points.length) :
    r.Contains r.points[i] ∧
    (i + 1 < r.points.length →
      {r with stop := advance r.stop r.start 1}.Contains r.points[i]) ∧
    (0 < i → {r with start := advance r.start r.stop 1}.Contains r.points[i]) ∧
    (i = 0 → r.points[i] = ⟨r.start, r.rad⟩) ∧
    (i + 1 = r.points.length → r.points[i] = ⟨r.stop, r.rad⟩) := by
  have hv := hr
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
  have ht : i ≤ rectilinearDist r.start r.stop := by simpa [points] using hi
  have a := inside_along r.start.1 r.stop.1 i _
    (by unfold rectilinearDist; rcases hv.1 with h | h <;> simp [h]) ht
  have b := inside_along r.start.2 r.stop.2 i _
    (by unfold rectilinearDist; rcases hv.1 with h | h <;> simp [h]) ht
  simp only [points, List.length_ofFn, List.getElem_ofFn, advance, Contains, Diamond.mk.injEq]
  refine ⟨⟨trivial, a.1, b.1⟩, fun h => ⟨trivial, a.2.1 (by omega), b.2.1 (by omega)⟩,
    fun h => ⟨trivial, a.2.2.1 h, b.2.2.1 h⟩, fun h => ?_, fun h => ?_⟩
  · exact ⟨Prod.ext (a.2.2.2.1 h) (b.2.2.2.1 h), trivial⟩
  · exact ⟨Prod.ext (a.2.2.2.2 (by omega)) (b.2.2.2.2 (by omega)), trivial⟩

/-- Every point of a valid run lies in its box with the specified radius. -/
theorem contains_of_mem (hr : r.valid) (hx : x ∈ r.points) : r.Contains x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact (at_index hr i hi).1

private theorem link_contacts (hr : r.valid) (hs : s.valid) (hl : r.link s)
    (i j : ℕ) (hi : i < r.points.length) (hj : j < s.points.length) :
    if i + 1 = r.points.length ∧ j = 0 then r.points[i].Tight s.points[j]
    else r.points[i].Far s.points[j] := by
  simp only [link, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  have left := at_index hr i hi
  have right := at_index hs j hj
  split
  · next h => rw [left.2.2.2.2 h.1, right.2.2.2.1 h.2]; exact hl.1.1
  · next h =>
    by_cases he : i + 1 = r.points.length
    · have hj' : 0 < j := by omega
      have hn : s.start ≠ s.stop := by
        intro eq
        simp [points, rectilinearDist, eq] at hj
        omega
      exact far_of_apart (hl.2.resolve_left hn) left.1 (right.2.2.1 hj')
    · have hn : r.start ≠ r.stop := by
        intro eq
        simp [points, rectilinearDist, eq] at he hi
        omega
      exact far_of_apart (hl.1.2.resolve_left hn) (left.2.1 (by omega)) right.1

private theorem wire_points (hr : r.valid) : Wire r.points := by
  intro i j hi hj hij
  have hv := hr
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
  have hn : r.start ≠ r.stop := by
    intro eq
    simp [points, rectilinearDist, eq] at hj
    omega
  have hrad := hv.2.resolve_right (fun h => hn h.2)
  have dist : rectilinearDist r.points[i].pos r.points[j].pos = j - i := by
    simp only [points, List.getElem_ofFn, advance, rectilinearDist, along]
    rw [Ne, Prod.ext_iff] at hn
    rcases hv.1 with eq | eq <;> split_ifs <;> omega
  unfold Diamond.Tight Diamond.Far
  rw [dist, (at_index hr i hi).1.1,
    (at_index hr j hj).1.1, hrad]
  split <;> omega

end Run

/-- Two wires concatenate to a wire if the last and first points touch
and every other pair across the two wires is strictly separated. -/
theorem Wire.append {l t : List Diamond} (hl : Wire l) (ht : Wire t)
    (h : ∀ i j (hi : i < l.length) (hj : j < t.length),
      if i + 1 = l.length ∧ j = 0 then l[i].Tight t[j] else l[i].Far t[j]) :
    Wire (l ++ t) := by
  intro i j hi hj hij
  rw [List.length_append] at hi hj
  by_cases h₁ : j < l.length
  · rw [List.getElem_append_left (hij.trans h₁), List.getElem_append_left h₁]
    exact hl _ _ _ _ hij
  rw [List.getElem_append_right (le_of_not_gt h₁)]
  by_cases h₂ : i < l.length
  · simp only [List.getElem_append_left h₂, show j = i + 1 ↔
      i + 1 = l.length ∧ j - l.length = 0 by omega]
    exact h _ _ _ _
  simp only [List.getElem_append_right (le_of_not_gt h₂), show j = i + 1 ↔
    j - l.length = i - l.length + 1 by omega]
  exact ht _ _ _ _ (by omega)

namespace Run

/-- Check straight runs, their successive junctions and strict separation
of each run from all runs at least two positions later. -/
def check : List Run → Bool
  | [] => true
  | r :: rs => r.valid && check rs && match rs with
    | [] => true
    | s :: ss => r.link s && ss.all (r.apart ·)

/-- All runs in a list passing the chain check are valid. -/
theorem valid_of_check {r : Run} {rs : List Run} (h : check rs) (hr : r ∈ rs) : r.valid := by
  induction rs with
  | nil => simp at hr
  | cons a l ih =>
    simp only [check, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hm
    · exact h.1.1
    · exact ih h.1.2 hm

/-- Samples of a checked list of runs form a wire, including the junctions. -/
theorem wire_of_check {rs : List Run} (h : check rs) : Wire (rs.flatMap points) := by
  induction rs with
  | nil => simp [Wire]
  | cons a l ih =>
    simp only [check, Bool.and_eq_true] at h
    rw [List.flatMap_cons]
    apply (wire_points h.1.1).append (ih h.1.2)
    cases l with
    | nil => simp
    | cons b t =>
      have ⟨hl, ha⟩ := Bool.and_eq_true _ _ |>.mp h.2
      rw [List.flatMap_cons]
      intro i j hi hj
      by_cases hj' : j < b.points.length
      · rw [List.getElem_append_left hj']
        exact link_contacts h.1.1 (valid_of_check h.1.2 (by simp)) hl i j hi hj'
      · have hb : 0 < b.points.length := by simp [points]
        rw [ite_eq_right (by omega), List.getElem_append_right (le_of_not_gt hj')]
        have hm := List.getElem_mem (l := t.flatMap points) (n := j - b.points.length)
          (by rw [List.length_append] at hj; omega)
        obtain ⟨c, hc, hk⟩ := List.mem_flatMap.mp hm
        exact far_of_apart (List.all_eq_true.mp ha c hc)
          (at_index h.1.1 i hi).1
          (contains_of_mem (valid_of_check h.1.2 (List.mem_cons_of_mem _ hc)) hk)

end Run

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
