/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.Independent
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straight-line drawings of the tiled graph

The local drawing must also keep isolated guards off all edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness

/-- A crossing-free straight-line drawing that also keeps every vertex off every
nonincident closed segment. -/
def Drawn {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℝ × ℝ, Function.Injective f ∧
    (∀ ⦃v w z⦄, G.Adj v w → f z ∈ SimpleGraph.Segment (f v) (f w) → z = v ∨ z = w) ∧
    ∀ ⦃v w x y⦄, G.Adj v w → G.Adj x y → ({v, w} : Set V) ≠ {x, y} →
      SimpleGraph.Segment (f v) (f w) ∩ SimpleGraph.Segment (f x) (f y) ⊆
        ({f v, f w} : Set (ℝ × ℝ)) ∩ {f x, f y}

/-- Integral coordinates for verifying a finite straight-line drawing. -/
abbrev GridPoint := ℤ × ℤ

-- Place wires at the four compass points and the center. Within each subnetwork
-- the three auxiliary wires occupy the same barycentric positions.
private def mix (p q r : GridPoint) (a b c : ℤ) : GridPoint :=
  ((a * p.1 + b * q.1 + c * r.1) / (a + b + c),
   (a * p.2 + b * q.2 + c * r.2) / (a + b + c))

private def anchors : List GridPoint :=
  let n : GridPoint := (0, 6000000)
  let w : GridPoint := (-6000000, 0)
  let s : GridPoint := (0, -6000000)
  let e : GridPoint := (6000000, 0)
  let z : GridPoint := (0, 0)
  let aux (a b c : GridPoint) := [mix a b c 4 4 2, mix a b c 5 1 4, mix a b c 1 5 4]
  [n, w, s, e, z] ++ aux n w z ++ aux w z s ++ aux n z e

private def basePt (u : ℕ) : GridPoint :=
  anchors.getD (rings.findIdx fun ⟨s, r⟩ => decide (u < s + 2 * r)) (0, 0)

-- A clause center is close to the midpoint of the wires it uses in a binary clause,
-- and at the centroid for a three-literal clause.
private def spokes (f : Bool) : List (ℕ × GridPoint) :=
  (contacts f).flatMap fun ⟨a, b, c, d, e, g, h⟩ =>
    let centroid := mix (basePt a) (basePt c) (basePt e)
    let x := centroid 8 1 8
    let y := centroid 1 8 8
    let z := centroid 1 1 1
    [(a, x), (e, x), (c, y), (g, y), (b, z), (d, z), (h, z)]

-- Approximate a radial offset with integer arithmetic. A small tangential shift
-- separates the two phases. Nothing relies on the accuracy of the approximation.
private def offsetPt (p q : GridPoint) (r i : ℤ) : GridPoint :=
  let x := q.1 - p.1
  let y := q.2 - p.2
  let step (t : ℤ) := (t + (x * x + y * y) / t) / 2
  let d := step (step (step (x.natAbs + y.natAbs))) * 10000
  (p.1 + r * (10000 * x - 120 * i * y - i.natAbs * x) / d,
   p.2 + r * (10000 * y + 120 * i * x - i.natAbs * y) / d)

-- Both guard positions are on supporting lines of the cell. We can check their
-- potential edges even in cells where one or both guards will be isolated.
private def cellPoint (f : Bool) (v : ℕ) : GridPoint :=
  if v = 260 then (-6030000, 1000000) else if v = 261 then (6030000, 1000000)
  else if v < 176 then
    let outward : List (ℕ × GridPoint) :=
      [(17, (0, 8000000)), (35, (-8000000, 0)), (36, (0, -8000000)), (44, (8000000, 0))]
    let ray := ((outward ++ spokes f).find? fun p => p.1 / 2 == v / 2).getD (0, (0, 0))
    offsetPt (basePt v) ray.2 30000 (v - (ray.1 : ℤ))
  else
    let ray := (spokes f).getD (v - 176) (0, (0, 0))
    offsetPt ray.2 (basePt ray.1) 21500 0

/-- A sufficient test for two integral segments to be disjoint or meet only at a
shared endpoint: compare boxes, signed areas and the angles at shared ends. -/
def apart (a b c d : GridPoint) : Bool :=
  let detZ (p q r : GridPoint) :=
    (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
  decide (max a.1 b.1 < min c.1 d.1) || decide (max c.1 d.1 < min a.1 b.1) ||
  decide (max a.2 b.2 < min c.2 d.2) || decide (max c.2 d.2 < min a.2 b.2) ||
  decide (0 < detZ a b c * detZ a b d) || decide (0 < detZ c d a * detZ c d b) ||
  ((a == c || b == c) && detZ a b d != 0) || ((a == d || b == d) && detZ a b c != 0)

private def pieces (f : Bool) : List (ℕ × ℕ) :=
  (260, 35) :: (261, 44) :: cellEdges f

private def checkRow (f : Bool) (e : ℕ × ℕ) : Bool :=
  (pieces f).all fun h => e == h ||
    apart (cellPoint f e.1) (cellPoint f e.2) (cellPoint f h.1) (cellPoint f h.2)

open Cslib.Algorithms.Lean.Geometry (onSegment onSegment_of_mem)
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung
  (ori' ori'_swap segment_sep segment_share segment_comm)
open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment)

/-- Interpret an integral point as a point of the real coordinate plane. -/
def realPt (a : GridPoint) : ℝ × ℝ := (a.1, a.2)

/-- If two segments pass the integral separation test, each common point of the real
segments is an endpoint of both. The determinant cases use `Jung.segment_sep` and
`Jung.segment_share` after casting the integral coordinates. -/
theorem apart_sound {a b c d : GridPoint} {p : ℝ × ℝ} (h : apart a b c d)
    (hab : p ∈ SimpleGraph.Segment (realPt a) (realPt b))
    (hcd : p ∈ SimpleGraph.Segment (realPt c) (realPt d)) :
    p ∈ ({realPt a, realPt b} : Set (ℝ × ℝ)) ∩ {realPt c, realPt d} := by
  have h₁ := onSegment_of_mem (segment_eq_segment _ _ ▸ hab : p ∈ segment ℝ (realPt a) (realPt b))
  have h₂ := onSegment_of_mem (segment_eq_segment _ _ ▸ hcd : p ∈ segment ℝ (realPt c) (realPt d))
  simp only [onSegment, realPt] at h₁ h₂
  replace h₁ := of_decide_eq_true h₁
  replace h₂ := of_decide_eq_true h₂
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | ⟨hc, hd⟩) | ⟨hd, hc⟩
  · exact (not_lt.mpr (show min c.1 d.1 ≤ max a.1 b.1 by
      exact_mod_cast h₂.1.trans h₁.2.1) h).elim
  · exact (not_lt.mpr (show min a.1 b.1 ≤ max c.1 d.1 by
      exact_mod_cast h₁.1.trans h₂.2.1) h).elim
  · exact (not_lt.mpr (show min c.2 d.2 ≤ max a.2 b.2 by
      exact_mod_cast h₂.2.2.1.trans h₁.2.2.2) h).elim
  · exact (not_lt.mpr (show min a.2 b.2 ≤ max c.2 d.2 by
      exact_mod_cast h₁.2.2.1.trans h₂.2.2.2) h).elim
  · exfalso
    apply segment_sep (realPt a) (realPt b) (realPt c) (realPt d) _ ⟨hab, hcd⟩
    simp only [ori', realPt]
    exact_mod_cast h
  · exfalso
    apply segment_sep (realPt c) (realPt d) (realPt a) (realPt b) _ ⟨hcd, hab⟩
    simp only [ori', realPt]
    exact_mod_cast h
  · have he : ori' (realPt a) (realPt b) (realPt d) ≠ 0 := by
      simp only [ori', realPt]; exact_mod_cast hd
    rcases hc with rfl | rfl
    · have hp : p = realPt a := segment_share _ _ _ he ⟨hab, hcd⟩
      simp [hp]
    · rw [segment_comm] at hab
      have hp : p = realPt b := segment_share _ _ _ (by rw [ori'_swap]; exact neg_ne_zero.mpr he)
        ⟨hab, hcd⟩
      simp [hp]
  · have he : ori' (realPt a) (realPt b) (realPt c) ≠ 0 := by
      simp only [ori', realPt]; exact_mod_cast hc
    rw [segment_comm] at hcd
    rcases hd with rfl | rfl
    · have hp : p = realPt a := segment_share _ _ _ he ⟨hab, hcd⟩
      simp [hp]
    · rw [segment_comm] at hab
      have hp : p = realPt b := segment_share _ _ _ (by rw [ori'_swap]; exact neg_ne_zero.mpr he)
        ⟨hab, hcd⟩
      simp [hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in -- Reduce all finite coordinate terms for both flags.
private theorem edges_separated (f : Bool) : (pieces f).all (checkRow f) = true := by
  cases f <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in -- Reduce all finite coordinate terms for both flags.
private theorem points_distinct (f : Bool) : ((List.range 262).map (cellPoint f)).Nodup := by
  cases f <;> decide +kernel

private def extremes (f : Bool) (i : ℕ) : Bool :=
  let p := cellPoint f i
  if i = 17 then p == (0, 6030000) else if i = 35 then p == (-6030000, 0)
  else if i = 36 then p == (0, -6030000) else if i = 44 then p == (6030000, 0)
  else decide (p.1.natAbs ≤ 6030000 ∧ p.2.natAbs < 6030000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in -- Reduce all finite coordinate terms for both flags.
private theorem coordinates (f : Bool) : (List.range 262).all (extremes f) = true := by
  cases f <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in -- Reduce all finite coordinate terms for both flags.
private theorem incident (f : Bool) : ((List.range 262).all fun v =>
    (pieces f).any fun e => e.1 == v || e.2 == v) = true := by
  cases f <;> decide +kernel

private theorem endpoints (f : Bool) : ((pieces f).all fun e =>
    decide (e.1 < 262 ∧ e.2 < 262)) = true := by
  cases f <;> decide +kernel

private def locPt (f : Bool) (v : ℕ) := realPt (cellPoint f v)

private theorem grid_inj {f : Bool} {i j : ℕ} (hi : i < 262) (hj : j < 262)
    (he : locPt f i = locPt f j) : i = j := by
  apply List.inj_on_of_nodup_map (points_distinct f) (List.mem_range.mpr hi) (List.mem_range.mpr hj)
  exact Prod.ext (Int.cast_inj (α := ℝ) |>.mp (congrArg Prod.fst he))
    (Int.cast_inj (α := ℝ) |>.mp (congrArg Prod.snd he))

private theorem clean_edge {f : Bool} {e h : ℕ × ℕ} {p : ℝ × ℝ}
    (he : e ∈ pieces f) (hh : h ∈ pieces f)
    (hp : p ∈ SimpleGraph.Segment (locPt f e.1) (locPt f e.2))
    (hq : p ∈ SimpleGraph.Segment (locPt f h.1) (locPt f h.2)) :
    e = h ∨ (p = locPt f e.1 ∨ p = locPt f e.2) := by
  have hs := List.all_eq_true.mp (List.all_eq_true.mp (edges_separated f) e he) h hh
  rw [Bool.or_eq_true, beq_iff_eq] at hs
  exact hs.imp_right fun ha => (apart_sound ha hp hq).1

private theorem clean_point {f : Bool} {e : ℕ × ℕ} {i : ℕ} (hi : i < 262)
    (he : e ∈ pieces f)
    (hp : locPt f i ∈ SimpleGraph.Segment (locPt f e.1) (locPt f e.2)) :
    i = e.1 ∨ i = e.2 := by
  obtain ⟨h, hh, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp (incident f) i
    (List.mem_range.mpr hi))
  simp only [Bool.or_eq_true, beq_iff_eq] at hs
  have hq : locPt f i ∈ SimpleGraph.Segment (locPt f h.1) (locPt f h.2) := by
    rw [segment_eq_segment]
    rcases hs with rfl | rfl
    · exact left_mem_segment ..
    · exact right_mem_segment ..
  rcases clean_edge he hh hp hq with rfl | h'
  · exact hs.imp Eq.symm Eq.symm
  · have hb := of_decide_eq_true (List.all_eq_true.mp (endpoints f) e he)
    exact h'.imp (grid_inj hi hb.1) (grid_inj hi hb.2)

private theorem loc_bounds {f : Bool} {i : ℕ} (hi : i < 262) :
    -6030000 ≤ (locPt f i).1 ∧ (locPt f i).1 ≤ 6030000 ∧
    -6030000 ≤ (locPt f i).2 ∧ (locPt f i).2 ≤ 6030000 ∧
    ((locPt f i).2 = 6030000 → i = 17) := by
  have h := List.all_eq_true.mp (coordinates f) i (List.mem_range.mpr hi)
  simp only [extremes] at h
  unfold locPt realPt
  split_ifs at h <;> simp only [beq_iff_eq, decide_eq_true_eq] at h
  · rw [h]; norm_num; assumption
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  have hx : -6030000 ≤ (cellPoint f i).1 ∧ (cellPoint f i).1 ≤ 6030000 := by omega
  have hy : -6030000 < (cellPoint f i).2 ∧ (cellPoint f i).2 < 6030000 := by omega
  have h1 : -(6030000 : ℝ) ≤ (cellPoint f i).1 := by exact_mod_cast hx.1
  have h2 : ((cellPoint f i).1 : ℝ) ≤ 6030000 := by exact_mod_cast hx.2
  have h3 : -(6030000 : ℝ) < (cellPoint f i).2 := by exact_mod_cast hy.1
  have h4 : ((cellPoint f i).2 : ℝ) < 6030000 := by exact_mod_cast hy.2
  exact ⟨h1, h2, h3.le, h4.le, fun e => (h4.ne e).elim⟩

private theorem loc_contacts (f : Bool) :
    locPt f 17 = (0, 6030000) ∧ locPt f 35 = (-6030000, 0) ∧
      locPt f 36 = (0, -6030000) ∧ locPt f 44 = (6030000, 0) := by
  have h (i : ℕ) (hi : i < 262) := List.all_eq_true.mp (coordinates f) i (List.mem_range.mpr hi)
  have h₁ := h 17 (by decide)
  have h₂ := h 35 (by decide)
  have h₃ := h 36 (by decide)
  have h₄ := h 44 (by decide)
  norm_num [extremes] at h₁ h₂ h₃ h₄
  norm_num [locPt, realPt, h₁, h₂, h₃, h₄]

variable {m n : ℕ}

private abbrev Pt := ℝ × ℝ

private def col (p : Site m n) : ℤ := 16000000 * p.2.val
private def row (p : Site m n) : ℤ := -16000000 * p.1.val

private noncomputable def origin (p : Site m n) : Pt := (col p, row p)

private noncomputable def draw (bits : List Bool) (v : Node m n) : Pt :=
  origin v.1 + locPt (enabled bits v.1) v.2.val

-- The sum of floor and ceiling keeps track of strict and non-strict comparisons
-- with integral boundaries. This uses `Int.floor_lt` and `Int.lt_ceil`.
private theorem comparisons (x : ℝ) (i : ℤ) :
    (x < ↑i ↔ ⌊x⌋ + ⌈x⌉ < 2 * i) ∧ (↑i < x ↔ 2 * i < ⌊x⌋ + ⌈x⌉) ∧
    (x ≤ ↑i ↔ ⌊x⌋ + ⌈x⌉ ≤ 2 * i) ∧ (↑i ≤ x ↔ 2 * i ≤ ⌊x⌋ + ⌈x⌉) ∧
    (x = ↑i ↔ ⌊x⌋ + ⌈x⌉ = 2 * i) := by
  have := Int.floor_le_ceil x
  have := Int.ceil_le_floor_add_one x
  rw [le_antisymm_iff (a := x) (b := (i : ℝ))]
  simp only [← Int.floor_lt, ← Int.lt_ceil, ← Int.ceil_le, ← Int.le_floor]
  omega

private inductive Zone (m n : ℕ)
  | box (p : Site m n)
  | across (p q : Site m n)
  | down (p q : Site m n)
  | top (p q : Site m n)

-- Internal edges stay in closed squares. The interiors of connecting edges use
-- open strips, except that top exclusions can also run along the top of a square.
private def Holds (z : Pt) : Zone m n → Prop
  | .box p => ((col p - 6030000 : ℤ) : ℝ) ≤ z.1 ∧ z.1 ≤ ((col p + 6030000 : ℤ) : ℝ) ∧
      ((row p - 6030000 : ℤ) : ℝ) ≤ z.2 ∧ z.2 ≤ ((row p + 6030000 : ℤ) : ℝ) ∧
      (z.2 = ((row p + 6030000 : ℤ) : ℝ) → z.1 = (col p : ℝ))
  | .across p q => p.1 = q.1 ∧ p.2.val + 1 = q.2.val ∧
      ((col p + 6030000 : ℤ) : ℝ) < z.1 ∧ z.1 < ((col q - 6030000 : ℤ) : ℝ) ∧
      z.2 = (row p : ℝ)
  | .down p q => p.1.val + 1 = q.1.val ∧ p.2 = q.2 ∧
      ((row q + 6030000 : ℤ) : ℝ) < z.2 ∧ z.2 < ((row p - 6030000 : ℤ) : ℝ) ∧
      z.1 = (col p : ℝ)
  | .top p q => p.1 = q.1 ∧ p.1.val = 0 ∧ p.2.val + 1 = q.2.val ∧
      (col p : ℝ) < z.1 ∧ z.1 < (col q : ℝ) ∧ z.2 = ((row p + 6030000 : ℤ) : ℝ)

-- Compare the two coordinates against the integer box and strip boundaries.
private theorem zone_unique {z : Pt} {a b : Zone m n} (ha : Holds z a) (hb : Holds z b) :
    a = b := by
  have h₁ (x : ℝ) (i : ℤ) := (comparisons x i).1
  have h₂ (x : ℝ) (i : ℤ) := (comparisons x i).2.1
  have h₃ (x : ℝ) (i : ℤ) := (comparisons x i).2.2.1
  have h₄ (x : ℝ) (i : ℤ) := (comparisons x i).2.2.2.1
  have h₅ (x : ℝ) (i : ℤ) := (comparisons x i).2.2.2.2
  cases a <;> cases b <;>
    simp only [Holds, h₁, h₂, h₃, h₄, h₅, row, col, Zone.box.injEq, Zone.across.injEq,
      Zone.down.injEq, Zone.top.injEq, Prod.ext_iff, Fin.ext_iff] at ha hb ⊢ <;> omega

-- A point of the drawing identifies either a singleton vertex or the two endpoints
-- of the unique edge whose interior contains it. Inside a cell we read this label
-- from the local drawing. In each open strip it is determined by the strip itself.
private inductive LocalMark (bits : List Bool) (p : Site m n) (z : Pt) : Set (Node m n) → Prop
  | vertex (i : Fin 262) (h : z = locPt (enabled bits p) i.val) : LocalMark bits p z {(p, i)}
  | edge (i j : Fin 262) (he : (i.val, j.val) ∈ pieces (enabled bits p))
      (hp : z ∈ SimpleGraph.Segment (locPt (enabled bits p) i.val) (locPt (enabled bits p) j.val))
      (hl : z ≠ locPt (enabled bits p) i.val) (hr : z ≠ locPt (enabled bits p) j.val) :
      LocalMark bits p z {(p, i), (p, j)}

private theorem local_unique {bits : List Bool} {p : Site m n} {z : Pt} {s t : Set (Node m n)}
    (hs : LocalMark bits p z s) (ht : LocalMark bits p z t) : s = t := by
  cases hs with
  | vertex i hi =>
    subst z
    cases ht with
    | vertex j hj => rw [Fin.ext (grid_inj i.isLt j.isLt hj)]
    | edge j k he hp hl hr =>
      rcases clean_point i.isLt he hp with h | h
      · exact (hl (congrArg _ h)).elim
      · exact (hr (congrArg _ h)).elim
  | edge i j he hp hl hr =>
    cases ht with
    | vertex k hk =>
      subst z
      rcases clean_point k.isLt he hp with h | h
      · exact (hl (congrArg _ h)).elim
      · exact (hr (congrArg _ h)).elim
    | edge k l he' hp' _ _ =>
      rcases clean_edge he he' hp hp' with h | h | h
      · rw [Fin.ext (Prod.mk.inj h).1, Fin.ext (Prod.mk.inj h).2]
      · exact (hl h).elim
      · exact (hr h).elim

private def Label (bits : List Bool) (z : Pt) (s : Set (Node m n)) : Zone m n → Prop
  | .box p => LocalMark bits p (z - origin p) s
  | .across p q => s = {(p, 44), (q, 35)}
  | .down p q => s = {(p, 36), (q, 17)}
  | .top p q => s = {(p, 17), (q, 17)}

private def Seen (bits : List Bool) (z : Pt) (s : Set (Node m n)) :=
  ∃ a, Holds z a ∧ Label bits z s a

private theorem seen_unique {bits : List Bool} {z : Pt} {s t : Set (Node m n)}
    (hs : Seen bits z s) (ht : Seen bits z t) : s = t := by
  obtain ⟨a, ha, hs⟩ := hs
  obtain ⟨b, hb, ht⟩ := ht
  obtain rfl := zone_unique ha hb
  cases a with
  | box p => exact local_unique hs ht
  | across | down | top => exact hs.trans ht.symm

private theorem vertex_inside (bits : List Bool) (p : Site m n) (i : Fin 262) :
    Holds (draw bits (p, i)) (.box p) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := loc_bounds (f := enabled bits p) i.isLt
  simp only [Holds, draw, origin, Prod.fst_add, Prod.snd_add, Int.cast_sub, Int.cast_add,
    Int.cast_ofNat]
  refine ⟨by linarith, by linarith, by linarith, by linarith, fun h => ?_⟩
  rw [h₅ (add_left_cancel h), (loc_contacts _).1, add_zero]

private theorem vertex_seen (bits : List Bool) (v : Node m n) : Seen bits (draw bits v) {v} := by
  obtain ⟨p, i⟩ := v
  refine ⟨.box p, vertex_inside bits p i, LocalMark.vertex i ?_⟩
  simp only [draw, add_sub_cancel_left]

private theorem box_segment {p : Site m n} {x y z : Pt}
    (hx : Holds x (.box p)) (hy : Holds y (.box p))
    (hz : z ∈ SimpleGraph.Segment x y) : Holds z (.box p) := by
  obtain ⟨a, b, c, d, e⟩ := hx
  obtain ⟨a', b', c', d', e'⟩ := hy
  obtain ⟨t, ht, ht', h₁, h₂⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩
  · nlinarith only [a, a', ht, ht', h₁, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr a),
      mul_nonneg ht (sub_nonneg.mpr a')]
  · nlinarith only [b, b', ht, ht', h₁, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr b),
      mul_nonneg ht (sub_nonneg.mpr b')]
  · nlinarith only [c, c', ht, ht', h₂, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr c),
      mul_nonneg ht (sub_nonneg.mpr c')]
  · nlinarith only [d, d', ht, ht', h₂, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr d),
      mul_nonneg ht (sub_nonneg.mpr d')]
  · rcases ht.eq_or_lt with rfl | ht
    · simp at h₁ h₂; exact h₁.trans (e (h₂.symm.trans h))
    rcases ht'.eq_or_lt with rfl | ht'
    · simp at h₁ h₂; exact h₁.trans (e' (h₂.symm.trans h))
    have he := e (by
      by_contra hn
      linarith only [h, h₂, mul_nonneg ht.le (sub_nonneg.mpr d'),
        mul_pos (sub_pos.mpr ht') (sub_pos.mpr (lt_of_le_of_ne d hn))])
    have he' := e' (by
      by_contra hn
      linarith only [h, h₂, mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr d),
        mul_pos ht (sub_pos.mpr (lt_of_le_of_ne d' hn))])
    rw [h₁, he, he', sub_self, mul_zero, add_zero]

private theorem inside_seen {bits : List Bool} {p : Site m n} {i j : Fin 262} {z : Pt}
    (he : (i.val, j.val) ∈ pieces (enabled bits p))
    (hz : z ∈ SimpleGraph.Segment (draw bits (p, i)) (draw bits (p, j)))
    (hl : z ≠ draw bits (p, i)) (hr : z ≠ draw bits (p, j)) :
    Seen bits z {(p, i), (p, j)} := by
  refine ⟨.box p, box_segment (vertex_inside ..) (vertex_inside ..) hz,
    LocalMark.edge i j he ?_ ?_ ?_⟩
  · simp only [draw, segment_eq_segment, ← segment_translate_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [segment_eq_segment, add_sub_cancel_left]
  · exact fun h => hl ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
  · exact fun h => hr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

/-- Away from the two endpoints, `mem_openSegment_of_ne_left_right` and
`openSegment_eq_image'` give a strictly interior parameter. -/
private theorem strict_parameter {a b z : Pt} (hz : z ∈ SimpleGraph.Segment a b)
    (ha : z ≠ a) (hb : z ≠ b) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      z.1 = a.1 + t * (b.1 - a.1) ∧ z.2 = a.2 + t * (b.2 - a.2) := by
  rw [segment_eq_segment] at hz
  have hz' := mem_openSegment_of_ne_left_right ha.symm hb.symm hz
  rw [openSegment_eq_image'] at hz'
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hz'
  exact ⟨t, ht, ht', rfl, rfl⟩

private theorem across_seen {bits : List Bool} {p q : Site m n} {z : Pt}
    (hs : p.1 = q.1) (ht : p.2.val + 1 = q.2.val)
    (hz : z ∈ SimpleGraph.Segment (draw bits (p, 44)) (draw bits (q, 35)))
    (hl : z ≠ draw bits (p, 44)) (hr : z ≠ draw bits (q, 35)) :
    Seen bits z {(p, 44), (q, 35)} := by
  obtain ⟨t, h, h', hx, hy⟩ := strict_parameter hz hl hr
  refine ⟨.across p q, ⟨hs, ht, ?_, ?_, ?_⟩, rfl⟩
  all_goals
    have hc : (col q : ℝ) = col p + 16000000 := by
      simp only [col, ← ht]; push_cast; ring
    have hd : row p = row q := by simp only [row, hs]
    change z.1 = (origin p + locPt (enabled bits p) 44).1 +
      t * ((origin q + locPt (enabled bits q) 35).1 -
        (origin p + locPt (enabled bits p) 44).1) at hx
    change z.2 = (origin p + locPt (enabled bits p) 44).2 +
      t * ((origin q + locPt (enabled bits q) 35).2 -
        (origin p + locPt (enabled bits p) 44).2) at hy
    rw [(loc_contacts _).2.2.2, (loc_contacts _).2.1] at hx hy
    simp only [origin, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_sub,
      Int.cast_ofNat, hc, hd] at hx hy ⊢
    linarith

private theorem down_seen {bits : List Bool} {p q : Site m n} {z : Pt}
    (hs : p.1.val + 1 = q.1.val) (ht : p.2 = q.2)
    (hz : z ∈ SimpleGraph.Segment (draw bits (p, 36)) (draw bits (q, 17)))
    (hl : z ≠ draw bits (p, 36)) (hr : z ≠ draw bits (q, 17)) :
    Seen bits z {(p, 36), (q, 17)} := by
  obtain ⟨t, h, h', hx, hy⟩ := strict_parameter hz hl hr
  have hc : col p = col q := by simp only [col, ht]
  have hd : (row q : ℝ) = row p - 16000000 := by
    simp only [row, ← hs]; push_cast; ring
  change z.1 = (origin p + locPt (enabled bits p) 36).1 +
    t * ((origin q + locPt (enabled bits q) 17).1 - (origin p + locPt (enabled bits p) 36).1) at hx
  change z.2 = (origin p + locPt (enabled bits p) 36).2 +
    t * ((origin q + locPt (enabled bits q) 17).2 - (origin p + locPt (enabled bits p) 36).2) at hy
  rw [(loc_contacts _).2.2.1, (loc_contacts _).1] at hx hy
  refine ⟨.down p q, ⟨hs, ht, ?_, ?_, ?_⟩, rfl⟩ <;>
    simp only [origin, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_sub, Int.cast_ofNat,
      hc, hd] at hx hy ⊢ <;> linarith

private theorem top_seen {bits : List Bool} {p q : Site m n} {z : Pt}
    (hs : p.1 = q.1) (h0 : p.1.val = 0) (ht : p.2.val + 1 = q.2.val)
    (hz : z ∈ SimpleGraph.Segment (draw bits (p, 17)) (draw bits (q, 17)))
    (hl : z ≠ draw bits (p, 17)) (hr : z ≠ draw bits (q, 17)) :
    Seen bits z {(p, 17), (q, 17)} := by
  obtain ⟨t, h, h', hx, hy⟩ := strict_parameter hz hl hr
  have hc : (col q : ℝ) = col p + 16000000 := by
    simp only [col, ← ht]; push_cast; ring
  have hd : row p = row q := by simp only [row, hs]
  change z.1 = (origin p + locPt (enabled bits p) 17).1 +
    t * ((origin q + locPt (enabled bits q) 17).1 - (origin p + locPt (enabled bits p) 17).1) at hx
  change z.2 = (origin p + locPt (enabled bits p) 17).2 +
    t * ((origin q + locPt (enabled bits q) 17).2 - (origin p + locPt (enabled bits p) 17).2) at hy
  rw [(loc_contacts (enabled bits p)).1, (loc_contacts (enabled bits q)).1] at hx hy
  refine ⟨.top p q, ⟨hs, h0, ht, ?_, ?_, ?_⟩, rfl⟩ <;>
    simp only [origin, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_ofNat,
      hc, hd] at hx hy ⊢ <;> linarith

private theorem edge_seen {bits : List Bool} {a b : Node m n} {z : Pt}
    (he : (tiled m n bits).Adj a b)
    (hz : z ∈ SimpleGraph.Segment (draw bits a) (draw bits b))
    (hl : z ≠ draw bits a) (hr : z ≠ draw bits b) : Seen bits z {a, b} := by
  have symm (u v : Node m n) (h : z ∈ SimpleGraph.Segment (draw bits u) (draw bits v)) :
      z ∈ SimpleGraph.Segment (draw bits v) (draw bits u) := by
    rwa [segment_eq_segment, segment_symm, ← segment_eq_segment]
  have orient (r : Node m n → Node m n → Prop) (h : (SimpleGraph.fromRel r).Adj a b)
      (step : ∀ u v, r u v → z ∈ SimpleGraph.Segment (draw bits u) (draw bits v) →
        z ≠ draw bits u → z ≠ draw bits v → Seen bits z {u, v}) : Seen bits z {a, b} := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, h | h⟩
    · exact step a b h hz hl hr
    · rw [Set.pair_comm]
      exact step b a h (symm _ _ hz) hr hl
  unfold tiled at he
  refine orient _ he ?_
  rintro ⟨p, i⟩ ⟨q, j⟩ h hseg hleft hright
  rcases h with ⟨rfl, h | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ | ⟨hs, ht, rfl, rfl⟩ | ⟨hs, ht, h⟩
  · rw [cell, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact inside_seen (by simp [pieces, h]) hseg hleft hright
    · rw [Set.pair_comm]
      exact inside_seen (by simp [pieces, h]) (symm _ _ hseg) hright hleft
  · exact inside_seen (by simp [pieces]) hseg hleft hright
  · exact inside_seen (by simp [pieces]) hseg hleft hright
  · exact down_seen hs ht hseg hleft hright
  · rcases h with ⟨rfl, rfl⟩ | ⟨h0, _, rfl, rfl⟩
    · exact across_seen hs ht hseg hleft hright
    · exact top_seen hs h0 ht hseg hleft hright

/-- For every mask on an `m` by `2n` array, the tiled graph admits a straight-line
drawing with no crossings or vertices on unrelated edges. -/
theorem drawn_tiled (m n : ℕ) (bits : List Bool) : Drawn (tiled m n bits) := by
  have inj : Function.Injective (draw (m := m) (n := n) bits) := by
    intro u v huv
    have hu := vertex_seen bits u
    rw [huv] at hu
    have h := seen_unique hu (vertex_seen bits v)
    exact Set.mem_singleton_iff.mp (h ▸ Set.mem_singleton u : u ∈ ({v} : Set (Node m n)))
  have avoid {u v w : Node m n} (h : (tiled m n bits).Adj u v)
      (hw : draw bits w ∈ SimpleGraph.Segment (draw bits u) (draw bits v)) : w = u ∨ w = v := by
    by_cases hwu : draw bits w = draw bits u
    · exact .inl (inj hwu)
    by_cases hwv : draw bits w = draw bits v
    · exact .inr (inj hwv)
    have he := seen_unique (vertex_seen bits w) (edge_seen h hw hwu hwv)
    have : w ∈ ({u, v} : Set (Node m n)) := he ▸ Set.mem_singleton w
    exact this
  refine ⟨draw bits, inj, fun _ _ _ h hw => avoid h hw, ?_⟩
  intro u v x y huv hxy hne z hz
  rcases hz with ⟨hz, hz'⟩
  by_cases hzu : z = draw bits u
  · subst z; rcases avoid hxy hz' with rfl | rfl <;> simp
  by_cases hzv : z = draw bits v
  · subst z; rcases avoid hxy hz' with rfl | rfl <;> simp
  by_cases hzx : z = draw bits x
  · subst z; rcases avoid huv hz with rfl | rfl <;> simp
  by_cases hzy : z = draw bits y
  · subst z; rcases avoid huv hz with rfl | rfl <;> simp
  exact (hne (seen_unique (edge_seen huv hz hzu hzv) (edge_seen hxy hz' hzx hzy))).elim

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
