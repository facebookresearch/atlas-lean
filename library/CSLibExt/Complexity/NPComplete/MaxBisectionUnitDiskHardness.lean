/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxBisectionUnitDiskDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to MAXIMUM BISECTION on unit disk graphs

`satDec_polyManyOneRed_maxBisectionUnitDisk` uses a rectangular array of crossings to
encode a cut of a simple graph of maximum degree three. The array construction itself
works without a degree bound.

Each tile has two paths of length three and four corners. The left, right, bottom and top
path tips are at distance `1/2` from the tile center. Each adjacent pair of tips and a
probe form a triangle. A triangle contributes at most two cut edges, attainable for any
tip colors. Shifting a probe slightly removes one edge, so attaining two now requires
opposite tip colors. The tiles have spacing four: one more edge joins each path to the
next tile, propagating the left and bottom colors when every local bound is attained.

In the column for `(u, v)` the shifted probes require the column signal to differ from
`u`'s row signal and agree with `v`'s. An uncut edge costs just one lost joining edge.
Conversely, with at most `m` losses for `m` columns, one of the `m + 1` copies of the rows
has no defective tile. Its colors cut every column without defects. A second set of
vertices, all isolated, lets every cut extend to a bisection.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk

open MetaMathlibExt BitstringEncoding
open PlanarKMeans (RatCode point)
open UnitDiskDominatingSet (unitDiskGraph)
open MaxCutUnitDiskGraphs (MaxCutUnitDiskGraphsInstance toMaxCut)
open MaxCut (MaxCutInstance)
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Pair := ℕ × ℕ
private abbrev Edges := List Pair
private abbrev Mode := Bool × Bool

/-! ### The rectangular array

Each edge gets one column. The rank of an endpoint counts strictly smaller endpoint
occurrences. This leaves gaps but avoids enumerating the binary vertex bound. Each rank gets
one more row than there are columns. -/

private def ends (E : Edges) : List ℕ := E.map Prod.fst ++ E.map Prod.snd

private def rk (E : Edges) (v : ℕ) : ℕ := ((ends E).filter fun u => decide (u < v)).length

private def ht (E : Edges) := (ends E).length * (E.length + 1)

private def cells (E : Edges) := List.range E.length ×ˢ List.range (ht E)

private theorem mem_cells {E : Edges} {p : Pair} : p ∈ cells E ↔ p.1 < E.length ∧ p.2 < ht E := by
  rcases p with ⟨x, y⟩
  simp [cells]

private theorem nd_cells (E : Edges) : (cells E).Nodup := List.nodup_range.product List.nodup_range

private def col (E : Edges) (x : ℕ) := E.getD x (0, 0)

private def mode (E : Edges) (p : Pair) : Mode :=
  let e := col E p.1
  let r := p.2 / (E.length + 1)
  (decide (r = rk E e.1), decide (r = rk E e.2))

private def size (E : Edges) := 12 * (E.length * ht E)

private def slot (E : Edges) (p : Pair) (k : ℕ) := 12 * (p.1 + E.length * p.2) + k

private def tile (E : Edges) (i : ℕ) : Pair := (i / 12 % E.length, i / 12 / E.length)

private theorem tile_slot {E : Edges} {p : Pair} (hp : p ∈ cells E) {k : ℕ} (hk : k < 12) :
    tile E (slot E p k) = p ∧ slot E p k % 12 = k := by
  obtain ⟨hx, -⟩ := mem_cells.mp hp
  have hd : slot E p k / 12 = p.1 + E.length * p.2 := by
    rw [slot, Nat.mul_add_div (by decide : 0 < 12), Nat.div_eq_of_lt hk, Nat.add_zero]
  constructor
  · rw [tile, hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]
  · unfold slot; omega

private theorem slot_lt {E : Edges} {p : Pair} (hp : p ∈ cells E) {k : ℕ} (hk : k < 12) :
    slot E p k < size E := by
  obtain ⟨hx, hy⟩ := mem_cells.mp hp
  have h := Nat.mul_le_mul_left E.length (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at h
  unfold slot size
  omega

private theorem slot_tile {E : Edges} {i : ℕ} (hi : i < size E) :
    tile E i ∈ cells E ∧ slot E (tile E i) (i % 12) = i := by
  unfold size at hi
  have hw : 0 < E.length := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  refine ⟨mem_cells.mpr ⟨Nat.mod_lt _ hw, ?_⟩, ?_⟩
  · change i / 12 / E.length < ht E
    rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm (ht E)]
    omega
  · change 12 * (i / 12 % E.length + E.length * (i / 12 / E.length)) + i % 12 = i
    rw [Nat.mod_add_div, Nat.div_add_mod]

private def right (p : Pair) : Pair := (p.1 + 1, p.2)
private def up (p : Pair) : Pair := (p.1, p.2 + 1)

-- A corner contributes two edges to the cut. Moving its probe off one tip makes
-- this attainable only when the tips have opposite colors.
private def corner (b : Bool) (u v t : ℕ) : Edges :=
  (u, v) :: (u, t) :: if b then [] else [(v, t)]

private def inside (s : Mode) : Edges :=
  [(0, 1), (1, 8), (8, 9), (2, 3), (3, 10), (10, 11)] ++
    corner s.1 0 2 4 ++ corner false 1 2 5 ++ corner s.2 0 3 6 ++ corner false 1 3 7

private def link (b : Bool) (u v : ℕ) : Edges := if b then [(u, v)] else []

private def shift (E : Edges) (p e : Pair) : Pair := (slot E p e.1, slot E p e.2)

private def block (E : Edges) (p : Pair) : Edges :=
  (inside (mode E p)).map (shift E p) ++
    link (decide (p.1 + 1 < E.length)) (slot E p 9) (slot E (right p) 0) ++
    link (decide (p.2 + 1 < ht E)) (slot E p 11) (slot E (up p) 2)

private def wires (E : Edges) := (cells E).flatMap (block E)

private def cap (E : Edges) (p : Pair) :=
  14 + (decide (p.1 + 1 < E.length)).toNat + (decide (p.2 + 1 < ht E)).toNat

private def total (E : Edges) := ((cells E).map (cap E)).sum

-- Coordinates in hundredths of a unit, relative to the lower left of the tile.
private def dx (s : Mode) (k : ℕ) :=
  [150, 250, 200, 200, if s.1 then 105 else 110, 290, if s.2 then 105 else 110, 290,
    350, 450, 200, 200].getD k 0

private def dy (s : Mode) (k : ℕ) :=
  [200, 200, 150, 250, if s.1 then 112 else 110, 110, if s.2 then 288 else 290, 290,
    200, 200, 350, 450].getD k 0

private def xy (E : Edges) (p : Pair) (k : ℕ) : Pair :=
  (400 * p.1 + dx (mode E p) k, 400 * p.2 + dy (mode E p) k)

private def center (E : Edges) (i : ℕ) : Pair :=
  if i < size E then xy E (tile E i) (i % 12) else (0, 200 * i)

private def code (z : Pair) : RatCode × RatCode := (((z.1, 0), 100), ((z.2, 0), 100))

private def points (E : Edges) := (List.range (2 * size E)).map fun i => code (center E i)

private def board (E : Edges) (K : ℕ) : MaxCutUnitDiskGraphsInstance :=
  (points E, wires E, total E - E.length + K)

private theorem center_slot {E : Edges} {p : Pair} (hp : p ∈ cells E) {k : ℕ} (hk : k < 12) :
    center E (slot E p k) = xy E p k := by
  rw [center, ite_eq_left (slot_lt hp hk), (tile_slot hp hk).1, (tile_slot hp hk).2]

private theorem inside_spec : ∀ s : Mode, (inside s).Nodup ∧
    ∀ e ∈ inside s, e.1 < e.2 ∧ e.2 < 12 := by decide

private theorem mem_link {b : Bool} {i j : ℕ} {e : Pair} :
    e ∈ link b i j ↔ b = true ∧ e = (i, j) := by cases b <;> simp [link]

private theorem mem_block {E : Edges} {p e : Pair} : e ∈ block E p ↔
    (∃ a ∈ inside (mode E p), shift E p a = e) ∨
    (p.1 + 1 < E.length ∧ e = (slot E p 9, slot E (right p) 0)) ∨
    (p.2 + 1 < ht E ∧ e = (slot E p 11, slot E (up p) 2)) := by
  simp only [block, List.mem_append, List.mem_map, mem_link, decide_eq_true_eq, or_assoc]

/-! ### Distances and the edge list -/

private abbrev close (a b : Pair) : Prop :=
  ((a.1 : ℤ) - b.1)^2 + ((a.2 : ℤ) - b.2)^2 ≤ 10000

private theorem close_symm {a b : Pair} (h : close a b) : close b a := by
  unfold close at *
  linarith

private theorem close_bound {a b : Pair} (h : close a b) :
    a.1 ≤ b.1 + 100 ∧ b.1 ≤ a.1 + 100 ∧ a.2 ≤ b.2 + 100 ∧ b.2 ≤ a.2 + 100 := by
  have bound (x y : ℤ) (hx : x^2 + y^2 ≤ 10000) : -100 ≤ x ∧ x ≤ 100 := by
    constructor <;> nlinarith [sq_nonneg y]
  have hx := bound _ _ h
  unfold close at h
  rw [add_comm] at h
  have hy := bound _ _ h
  omega

private theorem dist_code (a b : Pair) :
    dist (point (code a)) (point (code b)) ≤ 1 ↔ close a b := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left zero_le_one, one_pow]
  simp only [Fin.sum_univ_two, point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs, code, RatCode.val, close]
  rw [← @Int.cast_le ℝ]
  push_cast
  constructor <;> intro h <;> linarith

private theorem offsets : ∀ (s : Mode) (i : Fin 12),
    105 ≤ dx s i ∧ 105 ≤ dy s i ∧
    (if i.val = 9 then dx s i = 450 ∧ dy s i = 200 else dx s i ≤ 350) ∧
    (if i.val = 11 then dx s i = 200 ∧ dy s i = 450 else dy s i ≤ 350) ∧
    (close (450, 200) (400 + dx s i, dy s i) ↔ i.val = 0) ∧
    (close (200, 450) (dx s i, 400 + dy s i) ↔ i.val = 2) := by decide

set_option maxHeartbeats 1600000 in
-- Check all pairs of the twelve offsets in each of the four probe configurations.
private theorem within : ∀ (s : Mode) (i j : Fin 12), i.val < j.val →
    (dx s i, dy s i) ≠ (dx s j, dy s j) ∧
    (close (dx s i, dy s i) (dx s j, dy s j) ↔ (i.val, j.val) ∈ inside s) := by decide

private theorem same_xy {E : Edges} {p : Pair} {i j : ℕ} (hij : i < j) (hj : j < 12) :
    xy E p i ≠ xy E p j ∧ (close (xy E p i) (xy E p j) ↔ (i, j) ∈ inside (mode E p)) := by
  have h := within (mode E p) ⟨i, by omega⟩ ⟨j, hj⟩ hij
  simpa [xy, Prod.ext_iff, close] using h

private theorem adjacent_x {E : Edges} {p q : Pair} {i j : ℕ} (hi : i < 12) (hj : j < 12)
    (hx : p.1 < q.1) (h : close (xy E p i) (xy E q j)) :
    i = 9 ∧ j = 0 ∧ q = right p := by
  obtain ⟨-, -, hi', -, -, -⟩ := offsets (mode E p) ⟨i, hi⟩
  obtain ⟨hb, hc, -, hd, he, -⟩ := offsets (mode E q) ⟨j, hj⟩
  have hh := close_bound h
  simp only [xy] at hh
  dsimp only at hi' hb hc hd he
  split at hi' <;> [skip; omega]
  have hy : q.2 = p.2 := by split at hd <;> omega
  have hx' : q.1 = p.1 + 1 := by omega
  refine ⟨by assumption, he.mp ?_, Prod.ext hx' hy⟩
  simpa [xy, close, hi'.1, hi'.2, hx', hy, mul_add, add_assoc] using h

private theorem adjacent_y {E : Edges} {p q : Pair} {i j : ℕ} (hi : i < 12) (hj : j < 12)
    (hy : p.2 < q.2) (h : close (xy E p i) (xy E q j)) :
    i = 11 ∧ j = 2 ∧ q = up p := by
  obtain ⟨-, -, -, hi', -, -⟩ := offsets (mode E p) ⟨i, hi⟩
  obtain ⟨hb, hc, hd, -, -, he⟩ := offsets (mode E q) ⟨j, hj⟩
  have hh := close_bound h
  simp only [xy] at hh
  dsimp only at hi' hb hc hd he
  split at hi' <;> [skip; omega]
  have hx : q.1 = p.1 := by split at hd <;> omega
  have hy' : q.2 = p.2 + 1 := by omega
  refine ⟨by assumption, he.mp ?_, Prod.ext hx hy'⟩
  simpa [xy, close, hi'.1, hi'.2, hx, hy', mul_add, add_assoc] using h

private theorem right_mem {E : Edges} {p : Pair} (hp : p ∈ cells E) (hx : p.1 + 1 < E.length) :
    right p ∈ cells E := mem_cells.mpr ⟨hx, (mem_cells.mp hp).2⟩

private theorem up_mem {E : Edges} {p : Pair} (hp : p ∈ cells E) (hy : p.2 + 1 < ht E) :
    up p ∈ cells E := mem_cells.mpr ⟨(mem_cells.mp hp).1, hy⟩

private theorem block_spec {E : Edges} {p e : Pair} (hp : p ∈ cells E) (he : e ∈ block E p) :
    tile E e.1 = p ∧ e.1 < e.2 ∧ e.2 < size E ∧ center E e.1 ≠ center E e.2 ∧
      close (center E e.1) (center E e.2) := by
  rcases mem_block.mp he with ⟨a, ha, rfl⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · obtain ⟨hl, hu⟩ := (inside_spec _).2 a ha
    have hi := hl.trans hu
    refine ⟨(tile_slot hp hi).1, Nat.add_lt_add_left hl _, slot_lt hp hu, ?_⟩
    simp only [shift, center_slot hp hi, center_slot hp hu]
    exact ⟨(same_xy hl hu).1, (same_xy hl hu).2.mpr ha⟩
  · have hr := right_mem hp hx
    refine ⟨(tile_slot hp (by decide : 9 < 12)).1, ?_, slot_lt hr (by decide : 0 < 12), ?_⟩
    · simp only [slot, right]; omega
    · simp only [center_slot hp (by decide : 9 < 12), center_slot hr (by decide : 0 < 12)]
      change (400 * p.1 + 450, 400 * p.2 + 200) ≠ (400 * (p.1 + 1) + 150, 400 * p.2 + 200) ∧
        close (400 * p.1 + 450, 400 * p.2 + 200) (400 * (p.1 + 1) + 150, 400 * p.2 + 200)
      simp [close, mul_add, add_assoc]
  · have hu := up_mem hp hy
    refine ⟨(tile_slot hp (by decide : 11 < 12)).1, ?_, slot_lt hu (by decide : 2 < 12), ?_⟩
    · have := (mem_cells.mp hp).1
      simp only [slot, up, Nat.mul_succ]; omega
    · simp only [center_slot hp (by decide : 11 < 12), center_slot hu (by decide : 2 < 12)]
      change (400 * p.1 + 200, 400 * p.2 + 450) ≠ (400 * p.1 + 200, 400 * (p.2 + 1) + 150) ∧
        close (400 * p.1 + 200, 400 * p.2 + 450) (400 * p.1 + 200, 400 * (p.2 + 1) + 150)
      simp [close, mul_add, add_assoc]

private theorem wire_spec {E : Edges} {e : Pair} (he : e ∈ wires E) :
    e.1 < e.2 ∧ e.2 < size E ∧ center E e.1 ≠ center E e.2 ∧
      close (center E e.1) (center E e.2) := by
  obtain ⟨_, hp, h⟩ := List.mem_flatMap.mp he
  exact (block_spec hp h).2

private theorem nd_wires (E : Edges) : (wires E).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun p hp => ?_,
    (nd_cells E).pairwise_of_forall_ne fun p hp q hq hne => ?_⟩
  · have hnd := (inside_spec (mode E p)).1.map (f := shift E p) (by
      intro a b h; simpa [shift, Prod.ext_iff, slot] using h)
    have ha (a : Pair) (h : a ∈ inside (mode E p)) : a.1 ≠ 9 ∧ a.1 ≠ 11 := by
      have test : ∀ s : Mode, ∀ a ∈ inside s, a.1 ≠ 9 ∧ a.1 ≠ 11 := by decide
      exact test _ a h
    have hl (b : Bool) (i j : ℕ) : (link b i j).Nodup := by cases b <;> simp [link]
    simp only [block, List.nodup_append, hnd, hl, true_and, List.mem_append, List.mem_map,
      mem_link]
    constructor
    · rintro _ ⟨a, h, rfl⟩ _ ⟨-, rfl⟩ eq
      exact (ha a h).1 (Nat.add_left_cancel (congrArg Prod.fst eq))
    · rintro _ (⟨a, h, rfl⟩ | ⟨-, rfl⟩) _ ⟨-, rfl⟩ eq
      · exact (ha a h).2 (Nat.add_left_cancel (congrArg Prod.fst eq))
      · exact absurd (Nat.add_left_cancel (congrArg Prod.fst eq)) (by decide : (9 : ℕ) ≠ 11)
  · exact List.disjoint_left.mpr fun _ h h' =>
      hne ((block_spec hp h).1.symm.trans (block_spec hq h').1)

private theorem wire_of_close_slots {E : Edges} {p q : Pair} {i j : ℕ}
    (hp : p ∈ cells E) (hq : q ∈ cells E) (hi : i < 12) (hj : j < 12)
    (hlt : slot E p i < slot E q j) (h : close (xy E p i) (xy E q j)) :
    (slot E p i, slot E q j) ∈ wires E := by
  refine List.mem_flatMap.mpr ⟨p, hp, mem_block.mpr ?_⟩
  by_cases hx : p.1 < q.1
  · obtain ⟨rfl, rfl, rfl⟩ := adjacent_x hi hj hx h
    exact Or.inr (Or.inl ⟨(mem_cells.mp hq).1, rfl⟩)
  by_cases hy : p.2 < q.2
  · obtain ⟨rfl, rfl, rfl⟩ := adjacent_y hi hj hy h
    exact Or.inr (Or.inr ⟨(mem_cells.mp hq).2, rfl⟩)
  have hmul := Nat.mul_le_mul_left E.length (le_of_not_gt hy)
  have hw : 0 < E.length := Nat.zero_lt_of_lt (mem_cells.mp hp).1
  unfold slot at hlt
  have hsame : p = q := Prod.ext (by omega) (Nat.eq_of_mul_eq_mul_left hw (by omega))
  subst q
  exact Or.inl ⟨(i, j), (same_xy (by omega : i < j) hj).2.mp h, rfl⟩

private theorem wire_of_close {E : Edges} {i j : ℕ} (hij : i < j)
    (h : close (center E i) (center E j)) : (i, j) ∈ wires E := by
  by_cases hj : j < size E
  · obtain ⟨hp, hi⟩ := slot_tile (hij.trans hj)
    obtain ⟨hq, hj'⟩ := slot_tile hj
    rw [center, ite_eq_left (hij.trans hj), center, ite_eq_left hj] at h
    have he := wire_of_close_slots hp hq (Nat.mod_lt i (by decide : 0 < 12))
      (Nat.mod_lt j (by decide : 0 < 12)) (by rwa [hi, hj']) h
    rwa [hi, hj'] at he
  · have hh := close_bound h
    rw [center, center, ite_eq_right hj] at hh
    split at hh
    · have hb := (offsets (mode E (tile E i)) ⟨i % 12, by omega⟩).1
      simp only [xy] at hh
      dsimp only at hb
      omega
    · dsimp only at hh; omega

private theorem points_length (E : Edges) : (points E).length = 2 * size E := by simp [points]

private theorem points_get (E : Edges) (i : Fin (points E).length) :
    (points E)[i] = code (center E i) := by
  change (points E)[i.val] = _
  simp [points]

private theorem board_wf (E : Edges) {K : ℕ} (hk : 0 < K) :
    MaxCutUnitDiskGraphs.WellFormed (board E K) := by
  refine ⟨?_, ?_, ⟨nd_wires E, ?_⟩, ?_, Nat.add_pos_right _ hk⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    simp [code]
  · change ((points E).map _).Nodup
    rw [points, List.map_map]
    refine List.nodup_range.map_on ?_
    intro i _ j _ h
    have he : center E i = center E j := by
      simpa [code, RatCode.val, Prod.ext_iff] using h
    have aux {u v : ℕ} (hlt : u < v) (heq : center E u = center E v) : False := by
      have hc : close (center E u) (center E v) := by rw [heq]; simp [close]
      exact (wire_spec (wire_of_close hlt hc)).2.2.1 heq
    exact le_antisymm (le_of_not_gt fun h => aux h he.symm) (le_of_not_gt fun h => aux h he)
  · intro e he
    change e ∈ wires E at he
    change e.1 < (points E).length ∧ e.2 < (points E).length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ wires E
    obtain ⟨hlt, hu, -⟩ := wire_spec he
    rw [points_length]
    exact ⟨by omega, by omega, hlt.ne, fun h => (not_lt_of_ge hlt.le) (wire_spec h).1⟩
  · change Cslib.Complexity.Karp.edgeGraph (points E).length (wires E) = unitDiskGraph (points E)
    ext i j
    change (i ≠ j ∧ ((i.val, j.val) ∈ wires E ∨ (j.val, i.val) ∈ wires E)) ↔
      i ≠ j ∧ (dist (point (points E)[i]) (point (points E)[j]) ≤ 1 ∨
        dist (point (points E)[j]) (point (points E)[i]) ≤ 1)
    rw [dist_comm (point (points E)[j]), or_self, points_get, points_get, dist_code]
    refine and_congr_right fun h => ⟨?_, ?_⟩
    · rintro (he | he)
      · exact (wire_spec he).2.2.2
      · exact close_symm (wire_spec he).2.2.2
    · intro hc
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => h (Fin.ext he)) with hlt | hlt
      · exact Or.inl (wire_of_close hlt hc)
      · exact Or.inr (wire_of_close hlt (close_symm hc))

/-! ### Local cut bounds -/

private def score (a : ℕ → Bool) (L : Edges) := L.countP fun e => a e.1 != a e.2

private theorem score_append (a : ℕ → Bool) (L M : Edges) :
    score a (L ++ M) = score a L + score a M := List.countP_append

private theorem corner_bound (a : ℕ → Bool) (b : Bool) (u v t : ℕ) :
    score a (corner b u v t) ≤ 2 ∧
    (score a (corner b u v t) = 2 → b = true → a u ≠ a v) := by
  cases b <;> cases hu : a u <;> cases hv : a v <;> cases ht : a t <;>
    simp [corner, score, hu, hv, ht]

private def path (a : ℕ → Bool) (i j k l : ℕ) := score a [(i, j), (j, k), (k, l)]

private theorem path_bound (a : ℕ → Bool) (i j k l : ℕ) :
    path a i j k l ≤ 3 ∧ (path a i j k l = 3 → a j = !a i ∧ a l = !a i) := by
  cases hi : a i <;> cases hj : a j <;> cases hk : a k <;> cases hl : a l <;>
    simp [path, score, hi, hj, hk, hl]

private theorem inside_score (a : ℕ → Bool) (s : Mode) :
    score a (inside s) = path a 0 1 8 9 + path a 2 3 10 11 +
      score a (corner s.1 0 2 4) + score a (corner false 1 2 5) +
      score a (corner s.2 0 3 6) + score a (corner false 1 3 7) := by
  simp only [inside, score_append, path]
  rw [← score_append a [(0, 1), (1, 8), (8, 9)] [(2, 3), (3, 10), (10, 11)]]
  rfl

private theorem inside_bound (a : ℕ → Bool) (s : Mode) :
    score a (inside s) ≤ 14 ∧ (score a (inside s) = 14 →
      a 9 = !a 0 ∧ a 11 = !a 2 ∧ (s.1 = true → a 0 ≠ a 2) ∧ (s.2 = true → a 0 = a 2)) := by
  rw [inside_score]
  obtain ⟨h₁, h₁'⟩ := path_bound a 0 1 8 9
  obtain ⟨h₂, h₂'⟩ := path_bound a 2 3 10 11
  obtain ⟨h₃, h₃'⟩ := corner_bound a s.1 0 2 4
  have h₄ := (corner_bound a false 1 2 5).1
  obtain ⟨h₅, h₅'⟩ := corner_bound a s.2 0 3 6
  have h₆ := (corner_bound a false 1 3 7).1
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨hv, ht⟩ := h₂' (by omega)
  refine ⟨(h₁' (by omega)).2, ht, h₃' (by omega), fun hs => ?_⟩
  have hne := h₅' (by omega) hs
  simpa [hv] using hne

private def paint (l d : Bool) (i : ℕ) :=
  [l, !l, d, !d, !l, l, !l, l, l, !l, d, !d].getD i false

private theorem paint_score (l d : Bool) (s : Mode) (h₁ : s.1 = true → l ≠ d)
    (h₂ : s.2 = true → l = d) : score (paint l d) (inside s) = 14 := by
  rcases s with ⟨a, b⟩
  revert h₁ h₂
  cases a <;> cases b <;> cases l <;> cases d <;> decide

private theorem link_bound (a : ℕ → Bool) (b : Bool) (i j : ℕ) :
    score a (link b i j) ≤ b.toNat ∧
    (score a (link b i j) = b.toNat ↔ (b = true → a i ≠ a j)) := by
  cases b <;> cases hi : a i <;> cases hj : a j <;>
    simp [link, score, hi, hj]

private theorem block_score (a : ℕ → Bool) (E : Edges) (p : Pair) :
    score a (block E p) = score (fun k => a (slot E p k)) (inside (mode E p)) +
      score a (link (decide (p.1 + 1 < E.length)) (slot E p 9) (slot E (right p) 0)) +
      score a (link (decide (p.2 + 1 < ht E)) (slot E p 11) (slot E (up p) 2)) := by
  simp only [block, List.countP_append, score, List.countP_map, Function.comp_def, shift]

private def good (a : ℕ → Bool) (E : Edges) (p : Pair) := score a (block E p) = cap E p

private theorem block_bound (a : ℕ → Bool) (E : Edges) (p : Pair) :
    score a (block E p) ≤ cap E p ∧ (good a E p →
      (p.1 + 1 < E.length → a (slot E (right p) 0) = a (slot E p 0)) ∧
      (p.2 + 1 < ht E → a (slot E (up p) 2) = a (slot E p 2)) ∧
      ((mode E p).1 = true → a (slot E p 0) ≠ a (slot E p 2)) ∧
      ((mode E p).2 = true → a (slot E p 0) = a (slot E p 2))) := by
  obtain ⟨hi, he⟩ := inside_bound (fun k => a (slot E p k)) (mode E p)
  obtain ⟨hx, hex⟩ := link_bound a (decide (p.1 + 1 < E.length)) (slot E p 9) (slot E (right p) 0)
  obtain ⟨hy, hey⟩ := link_bound a (decide (p.2 + 1 < ht E)) (slot E p 11) (slot E (up p) 2)
  unfold good cap
  rw [block_score]
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨hl, hd, hs⟩ := he (by omega)
  refine ⟨fun h' => ?_, fun h' => ?_, hs⟩
  · simpa [hl, eq_comm] using hex.mp (by omega) (decide_eq_true h')
  · simpa [hd, eq_comm] using hey.mp (by omega) (decide_eq_true h')

/-! ### Counting defects -/

private theorem col_mem {E : Edges} {x : ℕ} (hx : x < E.length) : col E x ∈ E := by
  rw [col, List.getD_eq_getElem _ _ hx]
  exact List.getElem_mem hx

private theorem active {E : Edges} {e : Pair} (he : e ∈ E) : e.1 ∈ ends E ∧ e.2 ∈ ends E :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩

private theorem rank_lt {E : Edges} {u : ℕ} (hu : u ∈ ends E) : rk E u < (ends E).length := by
  by_contra! h
  have he := (List.filter_sublist (p := fun v => decide (v < u))).eq_of_length_le h
  simpa using List.filter_eq_self.mp he u hu

private theorem rank_strict {E : Edges} {u v : ℕ} (hu : u ∈ ends E) (h : u < v) :
    rk E u < rk E v := by
  have aux (L : List ℕ) :
      (L.filter fun w => decide (w < u)).length + (if u ∈ L then 1 else 0) ≤
      (L.filter fun w => decide (w < v)).length := by
    induction L with
    | nil => simp
    | cons w L ih =>
      simp only [List.filter_cons, decide_eq_true_eq, List.mem_cons, apply_ite List.length,
        List.length_cons]
      by_cases hl : u ∈ L <;> simp [hl] at ih ⊢ <;> split_ifs <;> omega
  simpa [rk, hu] using aux (ends E)

private theorem rank_inj {E : Edges} {u v : ℕ} (hu : u ∈ ends E) (hv : v ∈ ends E)
    (h : rk E u = rk E v) : u = v := by
  rcases lt_trichotomy u v with h' | h' | h'
  · exact absurd h (rank_strict hu h').ne
  · exact h'
  · exact absurd h.symm (rank_strict hv h').ne

private def uncut (a : ℕ → Bool) (E : Edges) :=
  (Finset.range E.length).filter fun x => a (col E x).1 = a (col E x).2

private theorem uncut_score (a : ℕ → Bool) (E : Edges) :
    score a E + (uncut a E).card = E.length := by
  have hmap : (List.range E.length).map (col E) = E := by
    apply List.ext_getElem (by simp)
    intro i h h'
    rw [List.getElem_map, List.getElem_range, col, List.getD_eq_getElem _ _ h']
  have h := List.length_eq_length_filter_add (l := List.range E.length)
    (fun x => a (col E x).1 != a (col E x).2)
  have hd := List.toFinset_card_of_nodup ((List.nodup_range (n := E.length)).filter
    (fun x => !(a (col E x).1 != a (col E x).2)))
  rw [← hd, List.length_range] at h
  unfold score
  conv_lhs => lhs; rw [← hmap, List.countP_map, List.countP_eq_length_filter]
  simpa [uncut, List.toFinset_filter, List.toFinset_range, Function.comp_def] using h.symm

private def faults (b : ℕ → Bool) (E : Edges) :=
  (cells E).toFinset.filter fun p => score b (block E p) ≠ cap E p

private theorem count_bounds (b : ℕ → Bool) (E : Edges) :
    score b (wires E) + (faults b E).card ≤ total E ∧
    ((∀ p ∈ cells E, cap E p ≤ score b (block E p) + 1) →
      total E ≤ score b (wires E) + (faults b E).card) := by
  have hs : score b (wires E) = ∑ p ∈ (cells E).toFinset, score b (block E p) := by
    rw [List.sum_toFinset _ (nd_cells E)]
    exact List.countP_flatMap
  rw [hs, total, ← List.sum_toFinset _ (nd_cells E), faults, Finset.card_filter,
    ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro p _
    have := (block_bound b E p).1
    split <;> omega
  · intro h
    apply Finset.sum_le_sum
    intro p hp
    have := h p (List.mem_toFinset.mp hp)
    split <;> omega

private theorem total_ge (E : Edges) : E.length ≤ total E := by
  have h : ((cells E).map fun _ => 1).sum ≤ total E :=
    List.sum_le_sum fun p _ => by unfold cap; omega
  have hh : 0 < E.length → 0 < ht E := fun he => by
    unfold ht ends; simp only [List.length_append, List.length_map]; positivity
  have he : E.length ≤ E.length * ht E := by
    by_cases he : 0 < E.length
    · exact Nat.le_mul_of_pos_right _ (hh he)
    · omega
  apply he.trans
  simpa [cells, List.length_product] using h

-- A whole layer of rows avoids the defective tiles. Every defect can spoil only one column.
private theorem extract (E : Edges) (K : ℕ) (b : ℕ → Bool)
    (hb : total E - E.length + K ≤ score b (wires E)) :
    ∃ a : ℕ → Bool, K ≤ score a E := by
  have hcount := (count_bounds b E).1
  have hcard : (faults b E).card + K ≤ E.length := by omega
  let badRows := (faults b E).image fun p => p.2 % (E.length + 1)
  have hsmall : badRows.card < (Finset.range (E.length + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le (by omega)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  rw [Finset.mem_range] at hj
  let row := fun u => rk E u * (E.length + 1) + j
  let a := fun u => b (slot E (0, row u) 0)
  have hrow (u : ℕ) (hu : u ∈ ends E) : row u < ht E ∧ row u / (E.length + 1) = rk E u := by
    have hle := Nat.mul_le_mul_right (E.length + 1) (Nat.succ_le_of_lt (rank_lt hu))
    rw [Nat.succ_mul] at hle
    unfold row ht
    exact ⟨by omega, Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)⟩
  have hgood (u x : ℕ) (hu : u ∈ ends E) (hx : x < E.length) : good b E (x, row u) := by
    by_contra hn
    refine hj' (Finset.mem_image.mpr ⟨(x, row u), Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (mem_cells.mpr ⟨hx, (hrow u hu).1⟩), hn⟩, ?_⟩)
    simp [row, Nat.mod_eq_of_lt hj]
  have ha (u x : ℕ) (hu : u ∈ ends E) (hx : x < E.length) : b (slot E (x, row u) 0) = a u := by
    induction x with
    | zero => rfl
    | succ x ih =>
      have hs := ((block_bound b E _).2 (hgood u x hu (by omega))).1 hx
      exact hs.trans (ih (by omega))
  have hs : uncut a E ⊆ (faults b E).image Prod.fst := by
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_range] at hx
    by_contra hn
    have hv (y : ℕ) (hy : y < ht E) : b (slot E (x, y) 2) = b (slot E (x, 0) 2) := by
      induction y with
      | zero => rfl
      | succ y ih =>
        have hg : good b E (x, y) := by
          by_contra h
          exact hn (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (mem_cells.mpr ⟨hx, Nat.lt_of_succ_lt hy⟩), h⟩, rfl⟩)
        exact (((block_bound b E _).2 hg).2.1 hy).trans (ih (by omega))
    obtain ⟨hu, hw⟩ := active (col_mem hx)
    have h₁ := ((block_bound b E _).2 (hgood _ x hu hx)).2.2.1
      (by simp [mode, (hrow _ hu).2])
    have h₂ := ((block_bound b E _).2 (hgood _ x hw hx)).2.2.2
      (by simp [mode, (hrow _ hw).2])
    rw [ha _ x hu hx, hv _ (hrow _ hu).1] at h₁
    rw [ha _ x hw hx, hv _ (hrow _ hw).1] at h₂
    exact h₁ (he.trans h₂)
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  have := uncut_score a E
  exact ⟨a, by omega⟩

/-! ### Extending a cut -/

-- A horizontal signal is constant along its row. A vertical signal may change between
-- two successive rows; only the joining edge at that step then fails to cross.
private theorem fill (E : Edges) (H : ℕ → Bool) (V : Pair → Bool)
    (h₁ : ∀ p ∈ cells E, (mode E p).1 = true → H p.2 ≠ V p)
    (h₂ : ∀ p ∈ cells E, (mode E p).2 = true → H p.2 = V p) :
    ∃ b : ℕ → Bool, ∀ p ∈ cells E, cap E p ≤ score b (block E p) + 1 ∧
      (¬good b E p → V p ≠ V (up p)) := by
  let b := fun i => paint (H (tile E i).2) (V (tile E i)) (i % 12)
  have hb (p : Pair) (hp : p ∈ cells E) (k : ℕ) (hk : k < 12) :
      b (slot E p k) = paint (H p.2) (V p) k := by
    unfold b; rw [(tile_slot hp hk).1, (tile_slot hp hk).2]
  refine ⟨b, fun p hp => ?_⟩
  have hi : score (fun k => b (slot E p k)) (inside (mode E p)) = 14 := by
    rw [← paint_score (H p.2) (V p) (mode E p) (h₁ p hp) (h₂ p hp)]
    unfold score
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro e he
    obtain ⟨h, hu⟩ := (inside_spec _).2 _ he
    simp only [hb _ hp _ (h.trans hu), hb _ hp _ hu]
  have hx := (link_bound b (decide (p.1 + 1 < E.length)) (slot E p 9)
    (slot E (right p) 0)).2.mpr (by
      intro h
      rw [hb _ hp 9 (by decide), hb _ (right_mem hp (of_decide_eq_true h)) 0 (by decide)]
      change (!H p.2) ≠ H p.2
      simp)
  unfold good cap
  rw [block_score, hi, hx]
  constructor
  · have hle : (decide (p.2 + 1 < ht E)).toNat ≤ 1 := by
      cases decide (p.2 + 1 < ht E) <;> decide
    omega
  · intro hne heq
    apply hne
    congr 1
    apply (link_bound _ _ _ _).2.mpr
    intro h
    rw [hb _ hp 11 (by decide), hb _ (up_mem hp (of_decide_eq_true h)) 2 (by decide)]
    change (!V p) ≠ V (up p)
    simp [heq]

private theorem extend_cut {n K : ℕ} {E : Edges} (hw : MaxCut.WellFormed (n, E, K))
    (a : ℕ → Bool) (ha : K ≤ score a E) :
    ∃ b : ℕ → Bool, total E - E.length + K ≤ score b (wires E) := by
  classical
  let r := E.length + 1
  let H := fun y : ℕ => decide (∃ v ∈ ends E, rk E v = y / r ∧ a v = true)
  have hH (y v : ℕ) (hv : v ∈ ends E) (hy : y / r = rk E v) : H y = a v := by
    apply Bool.eq_iff_iff.mpr
    simp only [H, decide_eq_true_eq, hy]
    exact ⟨fun ⟨w, hw', hr, ha'⟩ => rank_inj hw' hv hr ▸ ha', fun h => ⟨v, hv, rfl, h⟩⟩
  -- Change at the start of the later endpoint's band, if the two demands disagree.
  let mid := fun e : Pair => max (rk E e.1) (rk E e.2) * r
  let V := fun p : Pair =>
    let e := col E p.1
    if (decide (p.2 < mid e) == decide (rk E e.1 < rk E e.2)) then !a e.1 else a e.2
  have aux (p : Pair) (hp : p ∈ cells E) :
      ((mode E p).1 = true → H p.2 ≠ V p) ∧ ((mode E p).2 = true → H p.2 = V p) := by
    let e := col E p.1
    have hm : e ∈ E := col_mem (mem_cells.mp hp).1
    obtain ⟨hu, hv⟩ := active hm
    have hne : rk E e.1 ≠ rk E e.2 := fun h => (hw.2 e hm).2.2.1 (rank_inj hu hv h)
    have hm' : p.2 < mid e ↔ p.2 / r < max (rk E e.1) (rk E e.2) :=
      (Nat.div_lt_iff_lt_mul (by unfold r; omega)).symm
    change (decide (p.2 / r = rk E e.1) = true → _) ∧ (decide (p.2 / r = rk E e.2) = true → _)
    simp only [decide_eq_true_eq]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [max_eq_right hlt.le] at hm'
      constructor
      · intro h; rw [hH _ _ hu h]; simp [V, ← show e = col E p.1 from rfl, hm', h, hlt]
      · intro h; rw [hH _ _ hv h]; simp [V, ← show e = col E p.1 from rfl, hm', h, hlt]
    · rw [max_eq_left hlt.le] at hm'
      constructor
      · intro h; rw [hH _ _ hu h]; simp [V, ← show e = col E p.1 from rfl, hm', h, hlt.not_gt]
      · intro h; rw [hH _ _ hv h]; simp [V, ← show e = col E p.1 from rfl, hm', h, hlt, hlt.not_gt]
  obtain ⟨b, hb⟩ := fill E H V (fun p hp => (aux p hp).1) (fun p hp => (aux p hp).2)
  have fault (p : Pair) (hp : p ∈ faults b E) :
      p.1 ∈ uncut a E ∧ p.2 + 1 = mid (col E p.1) := by
    obtain ⟨hc, h⟩ := Finset.mem_filter.mp hp
    have hcell := List.mem_toFinset.mp hc
    have hv := (hb p hcell).2 h
    simp only [V, up] at hv
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mem_cells.mp hcell).1, ?_⟩, ?_⟩
    · by_contra hn
      have he : (!a (col E p.1).1) = a (col E p.1).2 :=
        (by decide : ∀ x y : Bool, x ≠ y → (!x) = y) _ _ hn
      simp [he] at hv
    · by_contra hn
      have he : p.2 < mid (col E p.1) ↔ p.2 + 1 < mid (col E p.1) := by omega
      simp [he] at hv
  have hc : (faults b E).card ≤ (uncut a E).card := by
    apply Finset.card_le_card_of_injOn Prod.fst (fun p hp => (fault p hp).1)
    intro p hp q hq he
    exact Prod.ext he (Nat.add_right_cancel ((fault p hp).2.trans
      ((congrArg (fun x => mid (col E x)) he).trans (fault q hq).2.symm)))
  have ht := (count_bounds b E).2 fun p hp => (hb p hp).1
  have hu := uncut_score a E
  have := total_ge E
  exact ⟨b, by omega⟩

/-! ### Checking the source instance

Only endpoints are tested for the degree bound. In a simple edge list, mapping the
incident edges to their other endpoints gives the neighbors without repetitions. -/

private def incident (E : Edges) (u : ℕ) := E.filter fun e => decide (e.1 = u ∨ e.2 = u)

private theorem mem_incident {E : Edges} {v : ℕ} {e : Pair} :
    e ∈ incident E v ↔ e ∈ E ∧ (e.1 = v ∨ e.2 = v) := by simp [incident]

open Classical in
private theorem incident_degree {n K : ℕ} {E : Edges}
    (h : MaxCut.WellFormed (n, E, K)) (v : Fin n) :
    (incident E v).length = (edgeGraph n E).degree v := by
  let other := fun e : Pair => if e.1 = v.val then e.2 else e.1
  have orient (e : Pair) (he : e ∈ incident E v) :
      e = (v.val, other e) ∨ e = (other e, v.val) := by
    obtain ⟨hm, hv⟩ := mem_incident.mp he
    have hne := (h.2 _ hm).2.2.1
    rcases e with ⟨a, b⟩
    simp only [other] at *
    rcases hv with rfl | rfl <;> simp_all
  have nd : ((incident E v).map other).Nodup := by
    apply List.Nodup.map_on _ (h.1.filter _)
    intro e he f hf heq
    have ha := orient e he
    have hb := orient f hf
    rw [heq] at ha
    have hr := (h.2 e (mem_incident.mp he).1).2.2.2
    have hf' : f ∈ E := (mem_incident.mp hf).1
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ha.trans hb.symm
    · rw [ha] at hr; exact (hr (hb ▸ hf')).elim
    · rw [ha] at hr; exact (hr (hb ▸ hf')).elim
    · exact ha.trans hb.symm
  have hs : ((incident E v).map other).toFinset =
      ((edgeGraph n E).neighborFinset v).map Fin.valEmbedding := by
    ext a
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hm := (mem_incident.mp he).1
      have hcond := h.2 _ hm
      rcases orient e he with ha | ha
      · rw [ha] at hcond hm
        exact ⟨⟨_, hcond.2.1⟩, ⟨fun h => hcond.2.2.1 (congrArg Fin.val h), Or.inl hm⟩, rfl⟩
      · rw [ha] at hcond hm
        exact ⟨⟨_, hcond.1⟩, ⟨fun h => hcond.2.2.1 (congrArg Fin.val h.symm), Or.inr hm⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hne : w.val ≠ v.val := fun h => hw.1 (Fin.ext h.symm)
      rcases hw.2 with hm | hm
      · exact ⟨(v, w), mem_incident.mpr ⟨hm, Or.inl rfl⟩, by simp [other]⟩
      · exact ⟨(w, v), mem_incident.mpr ⟨hm, Or.inr rfl⟩, by simp [other, hne]⟩
  simpa only [List.toFinset_card_of_nodup nd, List.length_map, Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree] using congrArg Finset.card hs

private def valid (i : MaxCutInstance) : Bool :=
  let E := i.2.1
  decide (0 < i.2.2) && E.all fun e =>
    decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    decide ((E.filter fun f => decide (f = e)).length = 1) &&
    decide ((E.filter fun f => decide (f = (e.2, e.1))).length = 0) &&
    decide ((incident E e.1).length < 4) && decide ((incident E e.2).length < 4)

private theorem eq_count (E : Edges) (e : Pair) :
    (E.filter fun f => decide (f = e)).length = E.count e := by
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  congr 2

open Classical in
private theorem valid_iff (i : MaxCutInstance) :
    valid i = true ↔ SimpleMaxCutDegreeThree.WellFormed i := by
  obtain ⟨n, E, K⟩ := i
  simp only [valid, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, eq_count, List.count_eq_zero, and_assoc]
  constructor
  · rintro ⟨hk, h⟩
    have hw : MaxCut.WellFormed (n, E, K) := by
      constructor
      · apply List.nodup_iff_count_le_one.mpr
        intro e
        by_cases he : e ∈ E
        · exact (h e he).2.2.2.1.le
        · exact (List.count_eq_zero.mpr he).le.trans (Nat.zero_le _)
      · intro e he
        obtain ⟨hu, hv, hne, -, hr, -⟩ := h e he
        exact ⟨hu, hv, hne, hr⟩
    refine ⟨hw, fun v => ?_, hk⟩
    rw [← incident_degree hw]
    by_cases hn : incident E v = []
    · simp [hn]
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨hm, hv⟩ := mem_incident.mp he
    obtain ⟨h₁, h₂⟩ := (h e hm).2.2.2.2.2
    rcases hv with hv | hv
    · rw [hv] at h₁; exact Nat.le_of_lt_succ h₁
    · rw [hv] at h₂; exact Nat.le_of_lt_succ h₂
  · rintro ⟨hw, hd, hk⟩
    refine ⟨hk, fun e he => ?_⟩
    obtain ⟨hu, hv, hne, hr⟩ := hw.2 e he
    have h₁ := hd ⟨e.1, hu⟩
    have h₂ := hd ⟨e.2, hv⟩
    rw [← incident_degree hw] at h₁ h₂
    have hc : E.count e = 1 := le_antisymm (List.nodup_iff_count_le_one.mp hw.1 e)
      (List.count_pos_iff.mpr he)
    exact ⟨hu, hv, hne, hc, hr, Nat.lt_succ_of_le h₁, Nat.lt_succ_of_le h₂⟩

/-! ### Bisections and decision problems -/

private def across (S : Finset ℕ) (e : Pair) := (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)

private theorem score_of_cut {E C : Edges} {S : Finset ℕ} (hs : C.Sublist E)
    (hc : ∀ e ∈ C, across S e) :
    C.length ≤ score (fun i => decide (i ∈ S)) E := by
  let f := fun e : Pair => decide (e.1 ∈ S) != decide (e.2 ∈ S)
  have hf : C.filter f = C := by
    apply List.filter_eq_self.mpr
    intro e he
    rcases hc e he with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [f, h, h']
  rw [score, List.countP_eq_length_filter]
  exact hf ▸ (hs.filter f).length_le

private theorem cut_of_score {E : Edges} {K : ℕ} {a : ℕ → Bool} (ha : K ≤ score a E)
    {S : Finset ℕ} (hs : ∀ e ∈ E, (e.1 ∈ S ↔ a e.1 = true) ∧ (e.2 ∈ S ↔ a e.2 = true)) :
    ∃ C : Edges, C.Sublist E ∧ K ≤ C.length ∧ ∀ e ∈ C, across S e := by
  refine ⟨E.filter fun e => a e.1 != a e.2, List.filter_sublist,
    by rwa [score, List.countP_eq_length_filter] at ha, fun e he => ?_⟩
  obtain ⟨hm, hne⟩ := List.mem_filter.mp he
  obtain ⟨h₁, h₂⟩ := hs e hm
  rw [across, h₁, h₂]
  cases h : a e.1 <;> cases h' : a e.2 <;> simp_all

private theorem balanced {E : Edges} {K : ℕ} {b : ℕ → Bool}
    (h : total E - E.length + K ≤ score b (wires E)) :
    MaxBisectionUnitDiskFeasible (board E K) := by
  let s := size E
  let A := (Finset.range s).filter fun i => b i
  let B := (Finset.range (s - A.card)).image fun i => s + i
  have hA : A.card ≤ s := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (Finset.card_range _)
  have memA {i : ℕ} (hi : i ∈ A) : i < s := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have memB {i : ℕ} (hi : i ∈ B) : s ≤ i ∧ i < 2 * s := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hj; omega
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb => (memA ha).not_ge (memB hb).1
  have hm (i : ℕ) (hi : i < s) : i ∈ A ∪ B ↔ b i = true := by
    have hn : i ∉ B := fun h => hi.not_ge (memB h).1
    simp [hn, A, hi]
  have hlen : (points E).length = 2 * s := points_length _
  refine ⟨A ∪ B, ?_, ?_, cut_of_score h (fun e he => ?_)⟩
  · intro i hi
    change i < (points E).length
    rw [hlen]
    exact (Finset.mem_union.mp hi).elim (fun h => by have := memA h; omega) (fun h => (memB h).2)
  · change (A ∪ B).card = (points E).length / 2
    rw [hlen, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _
      (show Function.Injective (fun i => s + i) from fun _ _ he => Nat.add_left_cancel he),
      Finset.card_range]
    omega
  · obtain ⟨hl, hu, -⟩ := wire_spec he
    exact ⟨hm _ (hl.trans hu), hm _ hu⟩

private theorem board_correct {n K : ℕ} {E : Edges} (hw : MaxCut.WellFormed (n, E, K)) :
    MaxCut.MaxCutFeasible (n, E, K) ↔ MaxBisectionUnitDiskFeasible (board E K) := by
  constructor
  · rintro ⟨S, -, C, hs, hk, hc⟩
    obtain ⟨b, hb⟩ := extend_cut hw _ (hk.trans (score_of_cut (S := S) hs hc))
    exact balanced hb
  · rintro ⟨S, -, -, C, hs, hk, hc⟩
    obtain ⟨a, ha⟩ := extract E K _ (hk.trans (score_of_cut (S := S) hs hc))
    refine ⟨(Finset.range n).filter fun i => a i, fun _ hi =>
      Finset.mem_range.mp (Finset.mem_filter.mp hi).1, cut_of_score ha (fun e he => ?_)⟩
    obtain ⟨hu, hv, -⟩ := hw.2 e he
    change e.1 < n at hu
    change e.2 < n at hv
    simp [hu, hv]

private def target (i : MaxCutInstance) : MaxCutUnitDiskGraphsInstance :=
  if valid i then board i.2.1 i.2.2 else ([], [], 0)

private def reduce (x : List Bool) :=
  bitEncode ((bitDecode (α := MaxCutInstance) x).elim ([], [], 0) target)

private theorem reduce_correct (x : List Bool) :
    SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec x = maxBisectionUnitDiskDec (reduce x) := by
  classical
  have no : ¬MaxCutUnitDiskGraphs.WellFormed ([], [], 0) := fun h => (Nat.lt_irrefl 0) h.2.2.2.2
  unfold SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec maxBisectionUnitDiskDec reduce
  rw [bitDecode_bitEncode]
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [no]
  | some i =>
    rcases i with ⟨n, E, K⟩
    by_cases hw : SimpleMaxCutDegreeThree.WellFormed (n, E, K)
    · simp [target, valid_iff, hw, board_wf E hw.2.2,
        SimpleMaxCutDegreeThree.SimpleMaxCutDegreeThreeFeasible, board_correct hw.1]
    · simp [target, valid_iff, hw, no]

open Cslib.Complexity.PolynomialEncoding PolyRaw FrameLoop

/-! ### Polynomial-time operations on the actual binary encoding -/

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawGet (d : β) : PolyRaw fun q : List β × ℕ => q.1.getD q.2 d := by
  have hd : PolyRaw fun l : List β => (l ++ [d]).headD d := by
    obtain ⟨F, hF, h⟩ := (PolyRaw.id (α := List β)).append (const [d])
    refine ⟨fun s => firstFrame (F s), hF.comp polyFirstFrame, fun l => ?_⟩
    simp only [h]
    cases l <;> simp [encode_cons]
  refine (dropTakeOne.comp hd).congr fun q => ?_
  have he (l : List β) : (l ++ [d]).headD d = l.headD d := by cases l <;> rfl
  rw [he]
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]

private theorem rawFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).filter (p a) := by
  refine (listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite snd.singleton nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p a b <;> simp [h, ih]

private theorem rawAll {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw fun a => (l a).all fun b => p (a, b) := by
  have h := ((rawFilter (p := fun a b => p (a, b)) hl hp).comp length).pair (hl.comp length)
  apply (h.comp natEq).congr
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← List.countP_eq_length_filter, List.countP_eq_length, List.all_eq_true]

private theorem rawPairEq {u v : α → Pair} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun x => decide (u x = v x) := by
  refine (boolOp (· && ·) (((hu.comp fst).pair (hv.comp fst)).comp natEq)
    (((hu.comp snd).pair (hv.comp snd)).comp natEq)).congr fun x => ?_
  exact Bool.eq_iff_iff.mpr (by simp [Prod.ext_iff])

private theorem rawIncident {l : α → Edges} {v : α → ℕ} (hl : PolyRaw l) (hv : PolyRaw v) :
    PolyRaw fun a => incident (l a) (v a) := by
  apply rawFilter (p := fun a e => decide (e.1 = v a ∨ e.2 = v a)) hl
  refine (boolOp (· || ·) ((snd_fst.pair (fst.comp hv)).comp natEq)
    ((snd_snd.pair (fst.comp hv)).comp natEq)).congr fun x => ?_
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem rawValid : PolyRaw valid := by
  have hn : PolyRaw fun p : MaxCutInstance × Pair => p.1.1 := fst.comp fst
  have he : PolyRaw fun p : MaxCutInstance × Pair => p.1.2.1 := fst.comp snd_fst
  have hx : PolyRaw fun p : MaxCutInstance × Pair => p.2.1 := snd_fst
  have hy : PolyRaw fun p : MaxCutInstance × Pair => p.2.2 := snd_snd
  have count {f : MaxCutInstance × Pair → Pair} (hf : PolyRaw f) (n : ℕ) :
      PolyRaw fun p : MaxCutInstance × Pair =>
        decide ((p.1.2.1.filter fun t => decide (t = f p)).length = n) :=
    (((rawFilter (p := fun p t => decide (t = f p)) he (rawPairEq snd (fst.comp hf))).comp
      length).pair (const n)).comp natEq
  have degree {f : MaxCutInstance × Pair → ℕ} (hf : PolyRaw f) :
      PolyRaw fun p : MaxCutInstance × Pair => decide ((incident p.1.2.1 (f p)).length < 4) :=
    (((rawIncident he hf).comp length).pair (const 4)).comp natLt
  have h₁ := boolOp (· && ·) ((hx.pair hn).comp natLt) ((hy.pair hn).comp natLt)
  have h₂ := boolOp (fun b c => b && !c) h₁ ((hx.pair hy).comp natEq)
  have h₃ := boolOp (· && ·) (boolOp (· && ·) h₂ (count snd 1)) (count (hy.pair hx) 0)
  have h₄ := boolOp (· && ·) (boolOp (· && ·) h₃ (degree hx)) (degree hy)
  unfold valid
  apply boolOp (· && ·) (((const 0).pair snd_snd).comp natLt)
  exact rawAll snd_fst h₄

end

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawProduct {l : α → List β} {m : α → List γ} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw fun a => l a ×ˢ m a :=
  listFlatMap (f := fun a b => (m a).map fun c => (b, c)) hl
    (listMap (f := fun q c => (q.2, c)) (fst.comp hm) ((fst.comp snd).pair snd))

private theorem rawLookup (f : Mode → α → β) (hf : ∀ s, PolyRaw (f s)) :
    PolyRaw fun p : Mode × α => f p.1 p.2 := by
  have x : PolyRaw fun p : Mode × α => p.1.1 := fst.comp fst
  have y : PolyRaw fun p : Mode × α => p.1.2 := fst.comp snd
  have row (b : Bool) := y.ite (snd.comp (hf (b, true))) (snd.comp (hf (b, false)))
  refine (x.ite (row true) (row false)).congr ?_
  rintro ⟨⟨a, b⟩, i⟩
  cases a <;> cases b <;> rfl

private theorem rawEnds : PolyRaw ends :=
  (listMap (f := fun (_ : Edges) => Prod.fst) PolyRaw.id snd_fst).append
    (listMap (f := fun (_ : Edges) => Prod.snd) PolyRaw.id snd_snd)

private theorem rawHt : PolyRaw ht :=
  (rawEnds.comp length).natMul (length.comp succ)

-- All ranges are lengths of lists obtained by products and maps. In particular no loop
-- depends on the numerical value of an input vertex or on the vertex bound.
private theorem rawCells : PolyRaw cells := by
  have h := rawProduct rawEnds ((const 0).cons (rangeLength (α := Pair)))
  refine (rawProduct rangeLength (h.comp rangeLength)).congr fun E => ?_
  simp [List.length_product, cells, ht]

private theorem rawMode : PolyRaw fun q : Edges × Pair => mode q.1 q.2 := by
  have hc : PolyRaw fun q : Edges × Pair => col q.1 q.2.1 :=
    (fst.pair snd_fst).comp (rawGet (0, 0))
  have hr : PolyRaw fun q : Edges × Pair => q.2.2 / (q.1.length + 1) :=
    snd_snd.natDiv (fst.comp (length.comp succ))
  have h {v : Edges × Pair → ℕ} (hv : PolyRaw v) :
      PolyRaw fun q : Edges × Pair => decide (q.2.2 / (q.1.length + 1) = rk q.1 (v q)) :=
    (hr.pair ((rawFilter (p := fun q u => decide (u < v q)) (fst.comp rawEnds)
      ((snd.pair (fst.comp hv)).comp natLt)).comp length)).comp natEq
  exact (h (hc.comp fst)).pair (h (hc.comp snd))

private theorem rawSlot {l : α → Edges} {p : α → Pair} {k : α → ℕ} (hl : PolyRaw l) (hp : PolyRaw p)
    (hk : PolyRaw k) : PolyRaw fun a => slot (l a) (p a) (k a) :=
  ((const 12).natMul ((hp.comp fst).natAdd ((hl.comp length).natMul (hp.comp snd)))).natAdd hk

private theorem rawLink {t : α → Bool} {i j : α → ℕ}
    (ht : PolyRaw t) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun a => link (t a) (i a) (j a) := ht.ite (hi.pair hj).singleton nil

private theorem rawRight : PolyRaw fun q : Edges × Pair => decide (q.2.1 + 1 < q.1.length) :=
  ((snd_fst.comp succ).pair (fst.comp length)).comp natLt

private theorem rawUp : PolyRaw fun q : Edges × Pair => decide (q.2.2 + 1 < ht q.1) :=
  ((snd_snd.comp succ).pair (fst.comp rawHt)).comp natLt

private theorem rawBlock : PolyRaw fun q : Edges × Pair => block q.1 q.2 := by
  have hi : PolyRaw fun q : Edges × Pair => inside (mode q.1 q.2) :=
    (rawMode.pair (const 0)).comp (rawLookup (fun s (_ : ℕ) => inside s) (fun s => const _))
  have hs := listMap (f := fun (q : Edges × Pair) e => shift q.1 q.2 e) hi
    ((rawSlot (fst.comp fst) (fst.comp snd) snd_fst).pair
      (rawSlot (fst.comp fst) (fst.comp snd) snd_snd))
  have hx := rawLink rawRight (rawSlot fst snd (const 9))
    (rawSlot fst ((snd_fst.comp succ).pair snd_snd) (const 0))
  have hy := rawLink rawUp (rawSlot fst snd (const 11))
    (rawSlot fst (snd_fst.pair (snd_snd.comp succ)) (const 2))
  exact (hs.append hx).append hy

private theorem rawTotal : PolyRaw total := by
  let tokens := fun (E : Edges) (p : Pair) => List.replicate 14 true ++
    (if decide (p.1 + 1 < E.length) then [true] else []) ++
    (if decide (p.2 + 1 < ht E) then [true] else [])
  have h : PolyRaw fun q : Edges × Pair => tokens q.1 q.2 :=
    ((const (List.replicate 14 true)).append (rawRight.ite (const [true]) nil)).append
      (rawUp.ite (const [true]) nil)
  refine ((listFlatMap (f := tokens) rawCells h).comp length).congr fun E => ?_
  rw [List.length_flatMap, total]
  congr 2
  funext p
  unfold tokens cap
  cases decide (p.1 + 1 < E.length) <;> cases decide (p.2 + 1 < ht E) <;> simp

private theorem rawSize : PolyRaw size :=
  (const 12).natMul (length.natMul rawHt)

private theorem rawCenter : PolyRaw fun q : Edges × ℕ => center q.1 q.2 := by
  have hq : PolyRaw fun q : Edges × ℕ => q.2 / 12 := snd.natDiv (const 12)
  have hw : PolyRaw fun q : Edges × ℕ => q.1.length := fst.comp length
  have ht : PolyRaw fun q : Edges × ℕ => tile q.1 q.2 :=
    ((hq.pair hw).comp BinaryNatArith.natMod_raw).pair (hq.natDiv hw)
  have hm := (fst.pair ht).comp rawMode
  have hk : PolyRaw fun q : Edges × ℕ => q.2 % 12 :=
    (snd.pair (const 12)).comp BinaryNatArith.natMod_raw
  have hd (s : Mode) : PolyRaw (dx s) ∧ PolyRaw (dy s) := by
    unfold dx dy
    constructor <;> exact ((const _).pair PolyRaw.id).comp (rawGet 0)
  have hx := (hm.pair hk).comp (rawLookup dx fun s => (hd s).1)
  have hy := (hm.pair hk).comp (rawLookup dy fun s => (hd s).2)
  have hp := (((const 400).natMul (ht.comp fst)).natAdd hx).pair
    (((const 400).natMul (ht.comp snd)).natAdd hy)
  exact (((snd.pair (fst.comp rawSize)).comp natLt).ite hp
    ((const 0).pair ((const 200).natMul snd))).congr fun q => by simp [center, xy]

private theorem rawPoints : PolyRaw points := by
  have hr : PolyRaw fun E : Edges => List.range (2 * size E) := by
    refine ((rawProduct (const (List.range 24)) rawCells).comp rangeLength).congr fun E => ?_
    simp [cells, size, List.length_product, ← mul_assoc]
  have h : PolyRaw code := ((fst.pair (const 0)).pair (const 100)).pair
    ((snd.pair (const 0)).pair (const 100))
  exact listMap (f := fun E i => code (center E i)) hr (rawCenter.comp h)

private theorem rawTarget : PolyRaw target := by
  have he : PolyRaw fun i : MaxCutInstance => i.2.1 := snd_fst
  have hw : PolyRaw wires := listFlatMap (f := block) rawCells rawBlock
  have hk := ((he.comp rawTotal).natSub (he.comp length)).natAdd snd_snd
  exact rawValid.ite ((he.comp rawPoints).pair ((he.comp hw).pair hk)) (const ([], [], 0))

end

private theorem polyReduce : ComplexityTheory.IsPolyTime reduce := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  exact (decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd)
      polyDecodable_nat)) rawTarget ([], [], 0)).comp Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to MAXIMUM BISECTION on unit disk graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Díaz and Kamiński (2007), Corollary 11; ISGCI (gc_389). -/
public theorem satDec_polyManyOneRed_maxBisectionUnitDisk :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxBisectionUnitDiskDec :=
  SimpleMaxCutDegreeThree.satDec_polyManyOneRed_simpleMaxCutDegreeThree.trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk
