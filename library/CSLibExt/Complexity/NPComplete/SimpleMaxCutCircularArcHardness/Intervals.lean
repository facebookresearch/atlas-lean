/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness.Signals
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcDefs

/-!
# From lists of closed intervals to simple cuts

Label intervals by occurrence. Working with lists of colored intervals rather than sets
keeps the multiplicities of identical intervals and allows arbitrary colors on their copies.
The sum over ordered pairs counts each crossing twice.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget

open MaxCut (MaxCutInstance MaxCutFeasible)

/-- An interval or link with a color. -/
abbrev Colored := Pair × Bool

/-- Intersection test for intervals whose endpoints are in increasing order. -/
def meet (a b : Pair) : Bool := decide (a.1 ≤ b.2 ∧ b.1 ≤ a.2)

/-- Contribution of a pair to the cut. -/
def crossing (a b : Colored) : ℕ := if meet a.1 b.1 then diff a.2 b.2 else 0

/-- Crossing pairs from the first list to the second. -/
def mass (xs ys : List Colored) : ℕ := tally xs fun a => tally ys (crossing a)

private theorem crossing_comm (a b : Colored) : crossing a b = crossing b a := by
  have hm : meet a.1 b.1 = meet b.1 a.1 := by simp only [meet, and_comm]
  have hd : diff a.2 b.2 = diff b.2 a.2 := by cases a.2 <;> cases b.2 <;> rfl
  rw [crossing, crossing, hm, hd]

theorem mass_comm (xs ys : List Colored) : mass xs ys = mass ys xs := by
  unfold mass
  rw [tally_comm]
  exact tally_congr fun y _ => tally_congr fun x _ => crossing_comm x y

@[simp] theorem mass_append (xs ys zs : List Colored) :
    mass (xs ++ ys) zs = mass xs zs + mass ys zs := tally_append _ _ _

private theorem mass_append_right (xs ys zs : List Colored) :
    mass xs (ys ++ zs) = mass xs ys + mass xs zs := by
  rw [mass_comm, mass_append, mass_comm ys, mass_comm zs]

theorem mass_union (xs ys : List Colored) :
    mass (xs ++ ys) (xs ++ ys) = mass xs xs + mass ys ys + 2 * mass xs ys := by
  rw [mass_append, mass_append_right, mass_append_right, mass_comm ys xs]
  omega

theorem mass_le (xs ys : List Colored) : mass xs ys ≤ xs.length * ys.length := by
  calc
    _ ≤ tally xs (fun _ => tally ys (fun _ => 1)) := by
      apply tally_le
      intro x _
      apply tally_le
      intro y _
      unfold crossing diff
      split_ifs <;> decide
    _ = _ := by simp

theorem mass_zero {xs ys : List Colored}
    (h : ∀ a ∈ xs, ∀ b ∈ ys, crossing a b = 0) : mass xs ys = 0 := by
  unfold mass
  rw [tally_congr (g := fun _ => tally ys (fun _ => 0)) (fun a ha => tally_congr (h a ha))]
  simp

/-- Realize each intersection of distinct occurrences by one increasing edge. -/
def edges (xs : List Pair) : List Pair :=
  (List.range xs.length).flatMap fun i => (List.range xs.length).flatMap fun j =>
    if i < j ∧ meet (xs.getD i (0, 0)) (xs.getD j (0, 0)) then [(i, j)] else []

/-- A simple unweighted cut problem on the interval graph. -/
def instanceOf (xs : List Pair) (k : ℕ) : MaxCutInstance := (xs.length, edges xs, k)

private theorem edges_eq (xs : List Pair) :
    edges xs = ((List.range xs.length) ×ˢ (List.range xs.length)).filter (fun e =>
      decide (e.1 < e.2 ∧ meet (xs.getD e.1 (0, 0)) (xs.getD e.2 (0, 0)))) := by
  have eq (ys : List Pair) (f : Pair → Bool) :
      ys.filter f = ys.flatMap (fun x => if f x then [x] else []) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => by_cases h : f y <;> simp [h, ih]
  rw [eq]
  simp only [edges, SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map,
    decide_eq_true_eq]

private theorem mem_edges (xs : List Pair) (i j : ℕ) :
    (i, j) ∈ edges xs ↔ (i < xs.length ∧ j < xs.length) ∧ i < j ∧
      meet (xs.getD i (0, 0)) (xs.getD j (0, 0)) = true := by
  rw [edges_eq]
  simp only [List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]

private theorem simple (xs : List Pair) (k : ℕ) : MaxCut.WellFormed (instanceOf xs k) := by
  refine ⟨?_, ?_⟩
  · simp only [instanceOf, edges_eq]
    exact (List.nodup_range.product List.nodup_range).filter _
  rintro ⟨i, j⟩ he
  obtain ⟨⟨hi, hj⟩, hij, _⟩ := (mem_edges xs i j).mp he
  exact ⟨hi, hj, hij.ne, fun h => hij.not_gt ((mem_edges xs j i).mp h).2.1⟩

theorem wellFormed {xs : List Pair} {k : ℕ} (hk : 0 < k)
    (hx : ∀ a ∈ xs, a.1 ≤ a.2) : WellFormed (instanceOf xs k) := by
  let L := (xs.map Prod.snd).sum + 1
  let arc := fun i : Fin xs.length => xs.getD i.val (0, 0)
  have bound (i : Fin xs.length) : (arc i).1 ≤ (arc i).2 ∧ (arc i).2 < L := by
    have hi : arc i ∈ xs := by
      unfold arc
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact List.getElem_mem _
    exact ⟨hx _ hi, Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hi))⟩
  refine ⟨simple xs k, ⟨L, arc, fun v => ⟨(bound v).1.trans_lt (bound v).2, (bound v).2⟩,
    ?_⟩, hk⟩
  intro u v huv
  change Fin xs.length at u v
  change (Cslib.Complexity.Karp.edgeGraph xs.length (edges xs)).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have ne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu := bound u
  have hv := bound v
  change u ≠ v at huv
  rw [and_iff_right huv]
  simp only [true_and, mem_edges, u.isLt, v.isLt, meet, decide_eq_true_eq,
    CircularArcColoring.OnArc, hu.1, hv.1, ↓reduceIte]
  change (u.val < v.val ∧ (arc u).1 ≤ (arc v).2 ∧ (arc v).1 ≤ (arc u).2 ∨
    v.val < u.val ∧ (arc v).1 ≤ (arc u).2 ∧ (arc u).1 ≤ (arc v).2) ↔ _
  constructor
  · intro h
    exact ⟨max (arc u).1 (arc v).1, by omega, by omega, by omega⟩
  · rintro ⟨p, _, h1, h2⟩
    omega

private def color (xs : List Pair) (f : ℕ → Bool) :=
  (List.range xs.length).map fun i => (xs.getD i (0, 0), f i)

private theorem all_colors (ys : List Colored) :
    color (ys.map Prod.fst) (fun i => (ys.getD i ((0, 0), false)).2) = ys := by
  apply List.ext_getElem (by simp [color])
  intro i _ hi
  simp [color, List.getElem?_eq_getElem hi]

private theorem color_fst (xs : List Pair) (f : ℕ → Bool) :
    (color xs f).map Prod.fst = xs := by
  apply List.ext_getElem (by simp [color])
  intro i _ hi
  simp [color, List.getElem?_eq_getElem hi]

private theorem score_eq (xs : List Pair) (f : ℕ → Bool) :
    mass (color xs f) (color xs f) = 2 * signalScore (edges xs) f := by
  let c := fun i => (xs.getD i (0, 0), f i)
  let d := fun i j => if i < j then crossing (c i) (c j) else 0
  have h (i j : ℕ) : crossing (c i) (c j) = d i j + d j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [d, h, h.not_gt]
    · simp [d, crossing, diff]
    · simp [d, h, h.not_gt, crossing_comm (c j) (c i)]
  let is := List.range xs.length
  have he : signalScore (edges xs) f = tally is (fun i => tally is (d i)) := by
    simp only [signalScore, edges, tally_flatMap]
    apply tally_congr
    intro i _
    apply tally_congr
    intro j _
    unfold d crossing c
    split_ifs <;> simp_all only [tally_cons, tally_nil, Nat.add_zero] <;> tauto
  rw [he, two_mul]
  change mass (is.map c) (is.map c) = _
  simp only [mass, tally_map, h, tally_add]
  rw [tally_comm is is d]

private def cuts (f : ℕ → Bool) (e : Pair) := f e.1 != f e.2

private theorem filter_length (es : List Pair) (f : ℕ → Bool) :
    (es.filter (cuts f)).length = signalScore es f := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter_cons, signalScore, tally_cons]
    unfold signalScore at ih
    by_cases h : f e.1 = f e.2 <;> simp [cuts, h, diff, ih, Nat.add_comm]

theorem feasible_iff (xs : List Pair) (k : ℕ) : MaxCutFeasible (instanceOf xs k) ↔
    ∃ ys : List Colored, ys.map Prod.fst = xs ∧ 2 * k ≤ mass ys ys := by
  constructor
  · rintro ⟨S, _, C, hc, hk, h⟩
    let f := fun i => decide (i ∈ S)
    have hf : C.filter (cuts f) = C := by
      apply List.filter_eq_self.mpr
      intro e he
      rcases h e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [cuts, f, h₁, h₂]
    have hsub : (C.filter (cuts f)).Sublist ((edges xs).filter (cuts f)) := hc.filter _
    have hn := hsub.length_le
    rw [hf, filter_length] at hn
    exact ⟨color xs f, color_fst xs f, by rw [score_eq]; exact Nat.mul_le_mul_left 2 (hk.trans hn)⟩
  · rintro ⟨ys, rfl, h⟩
    let f := fun i => (ys.getD i ((0, 0), false)).2
    let n := (ys.map Prod.fst).length
    let S := (Finset.range n).filter fun i => f i = true
    have hf {i : ℕ} (hi : i < n) : i ∈ S ↔ f i = true := by simp [S, hi]
    have he := score_eq (ys.map Prod.fst) f
    rw [show color (ys.map Prod.fst) f = ys from all_colors ys] at he
    refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      (edges (ys.map Prod.fst)).filter (cuts f), List.filter_sublist, ?_, ?_⟩
    · rw [filter_length]
      exact Nat.le_of_mul_le_mul_left (h.trans_eq he) (by decide)
    rintro ⟨i, j⟩ hg
    obtain ⟨hm, hd⟩ := List.mem_filter.mp hg
    obtain ⟨hi, hj⟩ := ((mem_edges _ _ _).mp hm).1
    simp only [hf hi, hf hj]
    change (f i != f j) = true at hd
    cases hi' : f i <;> cases hj' : f j <;> simp [hi', hj'] at hd ⊢

/-- Long vertices per half. The quadratic term absorbs interactions between links. -/
def scale (m : ℕ) := m * m + 10 * m + 1

/-- Number of distinct singletons on each side. -/
def pins (q : ℕ) := 8 * q

/-- Left endpoint of the block. -/
def start (q r : ℕ) := (2 * pins q + 1) * r

/-- Both halves include this point. -/
def center (q r : ℕ) := start q r + pins q

/-- The interval of each of the long vertices on a side. -/
def bar (q r : ℕ) (right : Bool) : Pair :=
  if right then (center q r, center q r + pins q) else (start q r, center q r)

/-- Singletons on one side, excluding the center. -/
def points (q r : ℕ) (right : Bool) : List Pair :=
  (List.range (pins q)).map fun i =>
    let v := if right then center q r + 1 + i else start q r + i
    (v, v)

/-- A clique of long intervals with a set of private neighbors on each side. -/
def block (q r : ℕ) : List Pair :=
  List.replicate q (bar q r false) ++ List.replicate q (bar q r true) ++
    points q r false ++ points q r true

/-- Disjoint blocks, one per signal. -/
def blocks (q t : ℕ) := (List.range t).flatMap (block q)

/-- A link spans the two centers. -/
def bridge (q : ℕ) (e : Pair) : Pair := (center q e.1, center q e.2)

/-- Transport the color of each link to its interval. -/
def bridges (q : ℕ) (ls : List Colored) : List Colored := ls.map fun l => (bridge q l.1, l.2)

/-- All intervals in label order. -/
def arcs (q t : ℕ) (es : List Pair) := blocks q t ++ es.map (bridge q)

theorem arcs_length (q t : ℕ) (es : List Pair) :
    (arcs q t es).length = t * (q + q + pins q + pins q) + es.length := by
  have hl (r : ℕ) : (block q r).length = q + q + pins q + pins q := by
    simp [block, points, Nat.add_assoc]
  simp [arcs, blocks, List.length_flatMap, hl, List.map_const']

theorem start_mono (q : ℕ) {i j : ℕ} (h : i < j) :
    center q i + pins q < start q j := by
  have := Nat.mul_le_mul_left (2 * pins q + 1) (show i + 1 ≤ j from h)
  rw [Nat.mul_add, Nat.mul_one] at this
  unfold center start
  omega

theorem in_block {q r : ℕ} {a : Pair} (h : a ∈ block q r) :
    start q r ≤ a.1 ∧ a.2 ≤ center q r + pins q := by
  simp only [block, List.mem_append, List.mem_replicate, points, List.mem_map,
    List.mem_range, bar, Bool.false_eq_true, ↓reduceIte] at h
  rcases h with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
    simp [center] <;> omega

theorem arcs_ordered (q t : ℕ) {es : List Pair} (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < t) :
    ∀ a ∈ arcs q t es, a.1 ≤ a.2 := by
  intro a ha
  rw [arcs, List.mem_append] at ha
  rcases ha with h | h
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
    simp only [block, List.mem_append, List.mem_replicate, points, List.mem_map,
      bar, Bool.false_eq_true, ↓reduceIte] at hr
    rcases hr with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) <;>
      simp [center]
  · obtain ⟨e, h', rfl⟩ := List.mem_map.mp h
    have := start_mono q (he e h').1
    simp only [bridge, center] at *
    omega

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget
