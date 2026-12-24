/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Triangle-free segment graphs with unbounded chromatic number

For every palette size there is a finite family of nondegenerate closed line segments in the
real plane whose intersection graph is triangle-free and cannot be colored with that palette.

The source states this for positive palette sizes; the empty palette (a nonempty family) is
included here. This is Theorem 1 of Pawlik, Kozik, Krawczyk, Lasoń, Micek, Trotter and Walczak,
*Triangle-free intersection graphs of line segments with large chromatic number*,
arXiv:1209.1595v1. The proof is promoted from an earlier FormalizedPapers
formalization in `FormalizedPapers.Combinatorics.PawlikEtAl2012.SegmentGraphs.Basic`
and `FormalizedPapers.Combinatorics.PawlikEtAl2012.SegmentGraphs.Construction`.

The construction uses affine-height segments together with rectangular windows that track
independent sets. It places scaled copies in the windows and uses a diagonal segment to force
a new color on a window's independent set.
-/

namespace SimpleGraph

/-- The intersection graph of an indexed family of sets. Two distinct indices are adjacent
when their sets have a common point. -/
public def intersectionGraph {ι : Type*} {α : Type*} (s : ι → Set α) :
    SimpleGraph ι :=
  fromRel fun v w => (s v ∩ s w).Nonempty

/-- Adjacency in an intersection graph is intersection at distinct indices. -/
@[simp]
public theorem intersectionGraph_adj {ι : Type*} {α : Type*} {s : ι → Set α} {v w : ι} :
    (intersectionGraph s).Adj v w ↔ v ≠ w ∧ (s v ∩ s w).Nonempty := by
  rw [intersectionGraph, fromRel_adj, Set.inter_comm (s w) (s v), or_self]

open Set

noncomputable section

private structure Piece where
  slope : ℝ
  offset : ℝ
  low : ℝ
  high : ℝ
  deriving DecidableEq

private def Piece.x (s : Piece) (y : ℝ) : ℝ := s.slope * y + s.offset

private def Piece.points (s : Piece) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Icc s.low s.high ∧ z.1 = s.x z.2}

private def Piece.Meets (s t : Piece) : Prop :=
  ∃ y, y ∈ Icc s.low s.high ∧ y ∈ Icc t.low t.high ∧ s.x y = t.x y

private def Piece.Bounded (s : Piece) (c : ℝ) : Prop :=
  0 < s.low ∧ s.low < s.high ∧ s.high < 1 ∧
    ∀ y ∈ Icc s.low s.high, 0 < s.x y ∧ s.x y < c

private def Piece.WeakBounded (s : Piece) : Prop :=
  0 < s.low ∧ s.low < s.high ∧ s.high < 1 ∧
    ∀ y ∈ Icc s.low s.high, 0 < s.x y ∧ s.x y ≤ 1

private lemma Piece.meets_symm {s t : Piece} (h : s.Meets t) : t.Meets s := by
  obtain ⟨y, hy, ht, he⟩ := h
  exact ⟨y, ht, hy, he.symm⟩

private lemma Piece.meets_iff {s t : Piece} :
    s.Meets t ↔ (s.points ∩ t.points).Nonempty := by
  constructor
  · rintro ⟨y, hs, ht, he⟩
    exact ⟨(s.x y, y), ⟨hs, rfl⟩, ⟨ht, he⟩⟩
  · rintro ⟨z, ⟨hs, he⟩, ⟨ht, hf⟩⟩
    exact ⟨z.2, hs, ht, he.symm.trans hf⟩

private lemma Piece.points_segment (s : Piece) (h : s.low < s.high) :
    s.points = segment ℝ (s.x s.low, s.low) (s.x s.high, s.high) := by
  ext z
  constructor
  · rintro ⟨hz, hx⟩
    let a := (s.high - z.2) / (s.high - s.low)
    let b := (z.2 - s.low) / (s.high - s.low)
    have hd : 0 < s.high - s.low := sub_pos.mpr h
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have hy : a * s.low + b * s.high = z.2 := by
      dsimp [a, b]
      field_simp
      ring
    refine ⟨a, b, div_nonneg (sub_nonneg.mpr hz.2) hd.le,
      div_nonneg (sub_nonneg.mpr hz.1) hd.le, hab, ?_⟩
    apply Prod.ext
    · change a * s.x s.low + b * s.x s.high = z.1
      rw [hx]
      dsimp [Piece.x]
      calc
        _ = s.slope * (a * s.low + b * s.high) + (a + b) * s.offset := by ring
        _ = _ := by rw [hy, hab]; ring
    · exact hy
  · rintro ⟨a, b, ha, hb, hab, he⟩
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change a * s.x s.low + b * s.x s.high = z.1 at hx
    change a * s.low + b * s.high = z.2 at hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith [mul_nonneg hb (sub_nonneg.mpr h.le),
        congrArg (fun x : ℝ => x * s.low) hab]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr h.le),
        congrArg (fun x : ℝ => x * s.high) hab]
    · dsimp [Piece.x] at hx ⊢
      calc
        z.1 = a * (s.slope * s.low + s.offset) +
            b * (s.slope * s.high + s.offset) := hx.symm
        _ = s.slope * (a * s.low + b * s.high) + (a + b) * s.offset := by ring
        _ = _ := by rw [hy, hab]; ring

private lemma Piece.points_injective {s t : Piece} (hs : s.low < s.high)
    (ht : t.low < t.high) (he : s.points = t.points) : s = t := by
  have sl : (s.x s.low, s.low) ∈ t.points := by
    rw [← he]; exact ⟨⟨le_rfl, hs.le⟩, rfl⟩
  have sh : (s.x s.high, s.high) ∈ t.points := by
    rw [← he]; exact ⟨⟨hs.le, le_rfl⟩, rfl⟩
  have tl : (t.x t.low, t.low) ∈ s.points := by
    rw [he]; exact ⟨⟨le_rfl, ht.le⟩, rfl⟩
  have th : (t.x t.high, t.high) ∈ s.points := by
    rw [he]; exact ⟨⟨ht.le, le_rfl⟩, rfl⟩
  have hl : s.low = t.low := le_antisymm tl.1.1 sl.1.1
  have hh : s.high = t.high := le_antisymm sh.1.2 th.1.2
  have e₁ : s.slope * s.low + s.offset = t.slope * s.low + t.offset := sl.2
  have e₂ : s.slope * s.high + s.offset = t.slope * s.high + t.offset := sh.2
  have em : s.slope = t.slope := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt hs))
    nlinarith only [e₁, e₂]
  have eb : s.offset = t.offset := by rw [em] at e₁; linarith
  cases s
  cases t
  simp_all

private structure Window where
  left : ℝ
  right : ℝ
  low : ℝ
  high : ℝ

private def Window.Basic (p : Window) : Prop :=
  0 < p.left ∧ p.left < p.right ∧ p.right < 1 ∧
    0 < p.low ∧ p.low < p.high ∧ p.high < 1

private def Window.Inner (p : Window) : Prop := p.Basic ∧ p.right < 3 / 4

private def Window.Inside (q p : Window) : Prop := p.low < q.low ∧ q.high < p.high

private def Window.Separated (p q : Window) : Prop := p.high < q.low ∨ q.high < p.low

private def Window.Pierces (p : Window) (s : Piece) : Prop :=
  s.low < p.low ∧ p.high < s.high ∧
    ∀ y ∈ Icc p.low p.high, p.right < s.x y

private def Window.Avoids (p : Window) (s : Piece) : Prop :=
  ∀ y ∈ Icc p.low p.high, y ∈ Icc s.low s.high → s.x y < p.left

private structure Placement where
  ox : ℝ
  oy : ℝ
  sx : ℝ
  sy : ℝ
  posx : 0 < sx
  posy : 0 < sy

private def Placement.X (f : Placement) (x : ℝ) : ℝ := f.ox + f.sx * x

private def Placement.Y (f : Placement) (y : ℝ) : ℝ := f.oy + f.sy * y

private def Placement.piece (f : Placement) (s : Piece) : Piece where
  slope := f.sx * s.slope / f.sy
  offset := f.ox + f.sx * s.offset - f.sx * s.slope * f.oy / f.sy
  low := f.Y s.low
  high := f.Y s.high

private def Placement.window (f : Placement) (p : Window) : Window where
  left := f.X p.left
  right := f.X p.right
  low := f.Y p.low
  high := f.Y p.high

private lemma Placement.x_strict (f : Placement) : StrictMono f.X := by
  intro a b h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h f.posx) _

private lemma Placement.y_strict (f : Placement) : StrictMono f.Y := by
  intro a b h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h f.posy) _

private lemma Placement.eval (f : Placement) (s : Piece) (y : ℝ) :
    (f.piece s).x (f.Y y) = f.X (s.x y) := by
  dsimp [Placement.piece, Placement.Y, Placement.X, Piece.x]
  field_simp [ne_of_gt f.posy]
  ring

private lemma Placement.y_surj (f : Placement) (y : ℝ) : ∃ z, f.Y z = y := by
  refine ⟨(y - f.oy) / f.sy, ?_⟩
  dsimp [Placement.Y]
  rw [mul_div_cancel₀ _ (ne_of_gt f.posy)]
  ring

private lemma Placement.domain (f : Placement) (s : Piece) (y : ℝ) :
    f.Y y ∈ Icc (f.piece s).low (f.piece s).high ↔ y ∈ Icc s.low s.high := by
  exact and_congr f.y_strict.le_iff_le f.y_strict.le_iff_le

private lemma Placement.meets (f : Placement) (s t : Piece) :
    (f.piece s).Meets (f.piece t) ↔ s.Meets t := by
  constructor
  · rintro ⟨y, hs, ht, he⟩
    obtain ⟨z, rfl⟩ := f.y_surj y
    rw [f.eval, f.eval] at he
    exact ⟨z, (f.domain s z).mp hs, (f.domain t z).mp ht,
      f.x_strict.injective he⟩
  · rintro ⟨y, hs, ht, he⟩
    refine ⟨f.Y y, (f.domain s y).mpr hs, (f.domain t y).mpr ht, ?_⟩
    rw [f.eval, f.eval, he]

private lemma Placement.injective (f : Placement) : Function.Injective f.piece := by
  intro s t he
  have hl : s.low = t.low := f.y_strict.injective (congrArg Piece.low he)
  have hh : s.high = t.high := f.y_strict.injective (congrArg Piece.high he)
  have hx : ∀ y, s.x y = t.x y := by
    intro y
    apply f.x_strict.injective
    rw [← f.eval, ← f.eval, he]
  have hb : s.offset = t.offset := by simpa [Piece.x] using hx 0
  have hm : s.slope = t.slope := by
    have := hx 1
    simp only [Piece.x, mul_one, hb, add_left_inj] at this
    exact this
  cases s
  cases t
  simp_all

private lemma Placement.pierces (f : Placement) {p : Window} {s : Piece}
    (h : p.Pierces s) : (f.window p).Pierces (f.piece s) := by
  refine ⟨f.y_strict h.1, f.y_strict h.2.1, ?_⟩
  intro y hy
  obtain ⟨z, rfl⟩ := f.y_surj y
  have hz : z ∈ Icc p.low p.high :=
    ⟨f.y_strict.le_iff_le.mp hy.1, f.y_strict.le_iff_le.mp hy.2⟩
  rw [f.eval]
  exact f.x_strict (h.2.2 z hz)

private lemma Placement.avoids (f : Placement) {p : Window} {s : Piece}
    (h : p.Avoids s) : (f.window p).Avoids (f.piece s) := by
  intro y hy hs
  obtain ⟨z, rfl⟩ := f.y_surj y
  have hz : z ∈ Icc p.low p.high :=
    ⟨f.y_strict.le_iff_le.mp hy.1, f.y_strict.le_iff_le.mp hy.2⟩
  rw [f.eval]
  exact f.x_strict (h z hz ((f.domain s z).mp hs))

private lemma Placement.separated (f : Placement) {p q : Window}
    (h : p.Separated q) : (f.window p).Separated (f.window q) := by
  exact h.imp (fun h => f.y_strict h) (fun h => f.y_strict h)

private def Window.placement (p : Window) (h : p.Basic) : Placement where
  ox := p.left
  oy := p.low
  sx := p.right - p.left
  sy := p.high - p.low
  posx := sub_pos.mpr h.2.1
  posy := sub_pos.mpr h.2.2.2.2.1

private lemma Window.place_x_bounds {p : Window} (h : p.Basic) {x : ℝ}
    (hx : 0 < x ∧ x ≤ 1) : p.left < (p.placement h).X x ∧
      (p.placement h).X x ≤ p.right := by
  have h₀ := (p.placement h).x_strict hx.1
  have h₁ := (p.placement h).x_strict.monotone hx.2
  simpa [Placement.X, Window.placement] using And.intro h₀ h₁

private lemma Window.place_y_bounds {p : Window} (h : p.Basic) {y : ℝ}
    (hy : 0 < y ∧ y < 1) : p.low < (p.placement h).Y y ∧
      (p.placement h).Y y < p.high := by
  have h₀ := (p.placement h).y_strict hy.1
  have h₁ := (p.placement h).y_strict hy.2
  simpa [Placement.Y, Window.placement] using And.intro h₀ h₁

private lemma Window.place_bounded {p : Window} (hp : p.Inner) {s : Piece}
    (hs : s.WeakBounded) : ((p.placement hp.1).piece s).Bounded (3 / 4) := by
  let f := p.placement hp.1
  have hl := p.place_y_bounds hp.1 ⟨hs.1, lt_trans hs.2.1 hs.2.2.1⟩
  have hh := p.place_y_bounds hp.1 ⟨lt_trans hs.1 hs.2.1, hs.2.2.1⟩
  refine ⟨lt_trans hp.1.2.2.2.1 hl.1, f.y_strict hs.2.1,
    lt_trans hh.2 hp.1.2.2.2.2.2, ?_⟩
  intro y hy
  obtain ⟨z, rfl⟩ := f.y_surj y
  have hz := hs.2.2.2 z ((f.domain s z).mp hy)
  rw [f.eval]
  have hb := p.place_x_bounds hp.1 hz
  exact ⟨lt_trans hp.1.1 hb.1, lt_of_le_of_lt hb.2 hp.2⟩

private lemma Window.place_inner {p q : Window} (hp : p.Inner) (hq : q.Basic) :
    ((p.placement hp.1).window q).Inner := by
  let f := p.placement hp.1
  have hl := p.place_x_bounds hp.1 ⟨hq.1, (lt_trans hq.2.1 hq.2.2.1).le⟩
  have hr := p.place_x_bounds hp.1 ⟨lt_trans hq.1 hq.2.1, hq.2.2.1.le⟩
  have hb := p.place_y_bounds hp.1 ⟨hq.2.2.2.1,
    lt_trans hq.2.2.2.2.1 hq.2.2.2.2.2⟩
  have ht := p.place_y_bounds hp.1 ⟨lt_trans hq.2.2.2.1 hq.2.2.2.2.1,
    hq.2.2.2.2.2⟩
  refine ⟨⟨lt_trans hp.1.1 hl.1, f.x_strict hq.2.1,
    lt_of_le_of_lt hr.2 hp.1.2.2.1,
    lt_trans hp.1.2.2.2.1 hb.1, f.y_strict hq.2.2.2.2.1,
    lt_trans ht.2 hp.1.2.2.2.2.2⟩, lt_of_le_of_lt hr.2 hp.2⟩

private lemma Window.place_inside {p q : Window} (hp : p.Basic) (hq : q.Basic) :
    ((p.placement hp).window q).Inside p := by
  exact ⟨(p.place_y_bounds hp ⟨hq.2.2.2.1,
    lt_trans hq.2.2.2.2.1 hq.2.2.2.2.2⟩).1,
    (p.place_y_bounds hp ⟨lt_trans hq.2.2.2.1 hq.2.2.2.2.1,
    hq.2.2.2.2.2⟩).2⟩

private lemma Window.root_disjoint {p : Window} (hp : p.Basic) {s t : Piece}
    (ht : t.WeakBounded) (hs : p.Pierces s ∨ p.Avoids s) :
    ¬s.Meets ((p.placement hp).piece t) := by
  let f := p.placement hp
  rintro ⟨y, hy, ht', he⟩
  obtain ⟨z, rfl⟩ := f.y_surj y
  have hz := (f.domain t z).mp ht'
  have hb := p.place_y_bounds hp ⟨lt_of_lt_of_le ht.1 hz.1,
    lt_of_le_of_lt hz.2 ht.2.2.1⟩
  have hx := p.place_x_bounds hp (ht.2.2.2 z hz)
  rw [f.eval] at he
  rcases hs with hs | hs
  · have := hs.2.2 (f.Y z) ⟨hb.1.le, hb.2.le⟩
    linarith
  · have := hs (f.Y z) ⟨hb.1.le, hb.2.le⟩ hy
    linarith

private lemma Window.roots_disjoint {p q : Window} (hp : p.Basic) (hq : q.Basic)
    (h : p.Separated q) {s t : Piece} (hs : s.WeakBounded) (ht : t.WeakBounded) :
    ¬((p.placement hp).piece s).Meets ((q.placement hq).piece t) := by
  rintro ⟨y, hy, hz, _⟩
  have sl := p.place_y_bounds hp ⟨hs.1, lt_trans hs.2.1 hs.2.2.1⟩
  have sh := p.place_y_bounds hp ⟨lt_trans hs.1 hs.2.1, hs.2.2.1⟩
  have tl := q.place_y_bounds hq ⟨ht.1, lt_trans ht.2.1 ht.2.2.1⟩
  have th := q.place_y_bounds hq ⟨lt_trans ht.1 ht.2.1, ht.2.2.1⟩
  change (p.placement hp).Y s.low ≤ y ∧ y ≤ (p.placement hp).Y s.high at hy
  change (q.placement hq).Y t.low ≤ y ∧ y ≤ (q.placement hq).Y t.high at hz
  rcases h with h | h <;> linarith

private lemma Window.separated_inside {p q r s : Window} (h : p.Separated q)
    (hr : r.Inside p) (hs : s.Inside q) : r.Separated s := by
  rcases h with h | h
  · exact Or.inl (lt_trans hr.2 (lt_trans h hs.1))
  · exact Or.inr (lt_trans hs.2 (lt_trans h hr.1))

private lemma Window.avoids_of_vertical {p q : Window} {s : Piece}
    (h : p.Separated q) (hs : q.low ≤ s.low ∧ s.high ≤ q.high) : p.Avoids s := by
  intro y hy hz
  rcases h with h | h <;> exfalso <;> linarith [hy.1, hy.2, hz.1, hz.2, hs.1, hs.2]

private lemma Window.inherit_pierces {p q : Window} {s : Piece}
    (h : q.Inside p) (hr : q.right ≤ p.right) (hs : p.Pierces s) : q.Pierces s := by
  refine ⟨lt_trans hs.1 h.1, lt_trans h.2 hs.2.1, ?_⟩
  intro y hy
  exact lt_of_le_of_lt hr (hs.2.2 y ⟨le_trans h.1.le hy.1, le_trans hy.2 h.2.le⟩)

private lemma Window.inherit_avoids {p q : Window} {s : Piece}
    (h : q.Inside p) (hl : p.left ≤ q.left) (hs : p.Avoids s) : q.Avoids s := by
  intro y hy hz
  exact lt_of_lt_of_le (hs y ⟨le_trans h.1.le hy.1, le_trans hy.2 h.2.le⟩ hz) hl

private def Window.diagonal (p : Window) : Piece where
  slope := (1 - p.left) / (p.high - p.low)
  offset := p.left - (1 - p.left) / (p.high - p.low) * p.low
  low := p.low
  high := p.high

private lemma Window.diag_low (p : Window) : p.diagonal.x p.low = p.left := by
  dsimp [diagonal, Piece.x]
  ring

private lemma Window.diag_high {p : Window} (hp : p.Basic) : p.diagonal.x p.high = 1 := by
  dsimp [diagonal, Piece.x]
  field_simp [sub_ne_zero.mpr (ne_of_gt hp.2.2.2.2.1)]
  ring

private lemma Window.diag_strict {p : Window} (hp : p.Basic) : StrictMono p.diagonal.x := by
  have hm : 0 < p.diagonal.slope := div_pos
    (sub_pos.mpr (lt_trans hp.2.1 hp.2.2.1)) (sub_pos.mpr hp.2.2.2.2.1)
  intro a b hab
  exact add_lt_add_left (mul_lt_mul_of_pos_left hab hm) _

private lemma Window.diag_bounded {p : Window} (hp : p.Basic) : p.diagonal.WeakBounded := by
  refine ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, ?_⟩
  intro y hy
  change y ∈ Icc p.low p.high at hy
  have hl := (p.diag_strict hp).monotone hy.1
  have hh := (p.diag_strict hp).monotone hy.2
  rw [p.diag_low] at hl
  rw [p.diag_high hp] at hh
  exact ⟨lt_of_lt_of_le hp.1 hl, hh⟩

private lemma Window.diag_meets {p : Window} (hp : p.Basic) {s : Piece}
    (hs : s.Bounded (3 / 4)) (h : p.Pierces s) : p.diagonal.Meets s := by
  have hb : p.low ∈ Icc s.low s.high :=
    ⟨h.1.le, (lt_trans hp.2.2.2.2.1 h.2.1).le⟩
  have ht : p.high ∈ Icc s.low s.high :=
    ⟨(lt_trans h.1 hp.2.2.2.2.1).le, h.2.1.le⟩
  have hf : Continuous (fun y => p.diagonal.x y - s.x y) := by
    dsimp [Piece.x]
    fun_prop
  have h₀ : p.diagonal.x p.low - s.x p.low ≤ 0 := by
    rw [p.diag_low]
    have := h.2.2 p.low ⟨le_rfl, hp.2.2.2.2.1.le⟩
    linarith [hp.2.1]
  have h₁ : 0 ≤ p.diagonal.x p.high - s.x p.high := by
    rw [p.diag_high hp]
    have := (hs.2.2.2 p.high ht).2
    linarith
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hp.2.2.2.2.1.le hf.continuousOn ⟨h₀, h₁⟩
  exact ⟨y, hy, ⟨le_trans h.1.le hy.1, le_trans hy.2 h.2.1.le⟩, sub_eq_zero.mp he⟩

private lemma Window.diag_avoids {p : Window} (hp : p.Basic) {s : Piece}
    (h : p.Avoids s) : ¬p.diagonal.Meets s := by
  rintro ⟨y, hy, hz, he⟩
  change y ∈ Icc p.low p.high at hy
  have hl := (p.diag_strict hp).monotone hy.1
  rw [p.diag_low, he] at hl
  exact (not_lt_of_ge hl) (h y hy hz)

private lemma Window.diags_disjoint {p q : Window} (h : p.Separated q) :
    ¬p.diagonal.Meets q.diagonal := by
  rintro ⟨y, hy, hz, _⟩
  change p.low ≤ y ∧ y ≤ p.high at hy
  change q.low ≤ y ∧ y ≤ q.high at hz
  rcases h with h | h <;> linarith

private structure Slices (p : Window) where
  lower : Window
  upper : Window
  lower_basic : lower.Basic
  upper_basic : upper.Basic
  lower_inside : lower.Inside p
  upper_inside : upper.Inside p
  separated : lower.Separated upper
  left_lower : p.left ≤ lower.left
  right_lower : lower.right ≤ p.right
  low_diag : ∀ y ∈ Icc lower.low lower.high, p.diagonal.x y < lower.left
  upper_left : 3 / 4 < upper.left
  high_diag : ∀ y ∈ Icc upper.low upper.high, upper.right < p.diagonal.x y

private lemma Window.slices_exist {p : Window} (hp : p.Inner) : Nonempty (Slices p) := by
  let a := (p.left + p.right) / 2
  let b := (a + p.right) / 2
  let v := (p.left + a) / 2
  have hpa : p.left < a := by dsimp [a]; linarith [hp.1.2.1]
  have hab : a < b := by dsimp [a, b]; linarith [hp.1.2.1]
  have hbr : b < p.right := by dsimp [a, b]; linarith [hp.1.2.1]
  have hv : p.left < v ∧ v < a := by dsimp [v]; constructor <;> linarith
  have hv₁ : v < 1 := by linarith [hp.1.2.2.1]
  have hc : Continuous p.diagonal.x := by
    change Continuous (fun y => p.diagonal.slope * y + p.diagonal.offset)
    fun_prop
  have hiv := intermediate_value_Icc hp.1.2.2.2.2.1.le hc.continuousOn
  rw [p.diag_low, p.diag_high hp.1] at hiv
  obtain ⟨y, hy, hey⟩ := hiv ⟨hv.1.le, hv₁.le⟩
  obtain ⟨z, hz, hez⟩ := hiv (show (15 / 16 : ℝ) ∈ Icc p.left 1 by
    constructor <;> linarith [hp.1.2.1, hp.2])
  have hly : p.low < y := (p.diag_strict hp.1).lt_iff_lt.mp (by
    rw [p.diag_low, hey]; exact hv.1)
  have hyh : y < p.high := (p.diag_strict hp.1).lt_iff_lt.mp (by
    rw [p.diag_high hp.1, hey]; exact hv₁)
  have hlz : p.low < z := (p.diag_strict hp.1).lt_iff_lt.mp (by
    rw [p.diag_low, hez]; linarith [hp.1.2.1, hp.2])
  have hzh : z < p.high := (p.diag_strict hp.1).lt_iff_lt.mp (by
    rw [p.diag_high hp.1, hez]; norm_num)
  have hyz : y < z := (p.diag_strict hp.1).lt_iff_lt.mp (by
    rw [hey, hez]; linarith [hp.2])
  obtain ⟨y₀, hy₀, hy₀'⟩ := exists_between hly
  obtain ⟨z₁, hz₁, hz₁'⟩ := exists_between hzh
  let l : Window := ⟨a, b, y₀, y⟩
  let u : Window := ⟨13 / 16, 7 / 8, z, z₁⟩
  refine ⟨⟨l, u, ?_, ?_, ⟨hy₀, hyh⟩, ⟨hlz, hz₁'⟩,
    Or.inl hyz, hpa.le, hbr.le, ?_, ?_, ?_⟩⟩
  · exact ⟨lt_trans hp.1.1 hpa, hab, lt_trans hbr hp.1.2.2.1,
      lt_trans hp.1.2.2.2.1 hy₀, hy₀', lt_trans hyh hp.1.2.2.2.2.2⟩
  · refine ⟨by norm_num, by norm_num, by norm_num,
      lt_trans hp.1.2.2.2.1 hlz, hz₁, lt_trans hz₁' hp.1.2.2.2.2.2⟩
  · intro t ht
    have hh := (p.diag_strict hp.1).monotone ht.2
    rw [hey] at hh
    exact lt_of_le_of_lt hh hv.2
  · change (3 / 4 : ℝ) < 13 / 16
    norm_num
  · intro t ht
    have hh := (p.diag_strict hp.1).monotone ht.1
    rw [hez] at hh
    change (7 / 8 : ℝ) < p.diagonal.x t
    linarith

private def Independent (S : Finset Piece) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬s.Meets t

private def TriangleFree (S : Finset Piece) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ u ∈ S, s ≠ t → t ≠ u → u ≠ s →
    s.Meets t → t.Meets u → u.Meets s → False

private def Proper (S : Finset Piece) (c : Piece → ℕ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s.Meets t → c s ≠ c t

private lemma Independent.singleton (s : Piece) : Independent {s} := by
  intro a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb
  exact (hab (ha.trans hb.symm)).elim

private lemma TriangleFree.singleton (s : Piece) : TriangleFree {s} := by
  intro a ha b hb c hc hab
  simp only [Finset.mem_singleton] at ha hb
  exact (hab (ha.trans hb.symm)).elim

private lemma Independent.union {S T : Finset Piece} (hS : Independent S) (hT : Independent T)
    (hST : ∀ s ∈ S, ∀ t ∈ T, ¬s.Meets t) : Independent (S ∪ T) := by
  intro s hs t ht hne he
  rcases Finset.mem_union.mp hs with hs | hs <;>
    rcases Finset.mem_union.mp ht with ht | ht
  · exact hS s hs t ht hne he
  · exact hST s hs t ht he
  · exact hST t ht s hs (Piece.meets_symm he)
  · exact hT s hs t ht hne he

private lemma TriangleFree.union {S T : Finset Piece} (hS : TriangleFree S) (hT : TriangleFree T)
    (hST : ∀ s ∈ S, ∀ t ∈ T, ¬s.Meets t) : TriangleFree (S ∪ T) := by
  intro s hs t ht u hu hst htu hus est etu eus
  rcases Finset.mem_union.mp hs with hs | hs
  · have ht' : t ∈ S := (Finset.mem_union.mp ht).resolve_right
      (fun ht => hST s hs t ht est)
    have hu' : u ∈ S := (Finset.mem_union.mp hu).resolve_right
      (fun hu => hST s hs u hu (Piece.meets_symm eus))
    exact hS s hs t ht' u hu' hst htu hus est etu eus
  · have ht' : t ∈ T := (Finset.mem_union.mp ht).resolve_left
      (fun ht => hST t ht s hs (Piece.meets_symm est))
    have hu' : u ∈ T := (Finset.mem_union.mp hu).resolve_left
      (fun hu => hST u hu s hs eus)
    exact hT s hs t ht' u hu' hst htu hus est etu eus

private lemma TriangleFree.attach {S T : Finset Piece} (hS : TriangleFree S) (hT : Independent T)
    (hn : ∀ d ∈ T, ∀ s ∈ S, ∀ t ∈ S, s ≠ t → d.Meets s → d.Meets t → ¬s.Meets t) :
    TriangleFree (S ∪ T) := by
  intro s hs t ht u hu hst htu hus est etu eus
  rcases Finset.mem_union.mp hs with hs | hs
  · rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp hu with hu | hu
      · exact hS s hs t ht u hu hst htu hus est etu eus
      · exact hn u hu s hs t ht hst eus (Piece.meets_symm etu) est
    · have hu' : u ∈ S := (Finset.mem_union.mp hu).resolve_right
        (fun hu => hT t ht u hu htu etu)
      exact hn t ht u hu' s hs hus etu (Piece.meets_symm est) eus
  · have ht' : t ∈ S := (Finset.mem_union.mp ht).resolve_right
      (fun ht => hT s hs t ht hst est)
    have hu' : u ∈ S := (Finset.mem_union.mp hu).resolve_right
      (fun hu => hT u hu s hs hus eus)
    exact hn s hs t ht' u hu' htu est (Piece.meets_symm eus) etu

private lemma Independent.image (f : Placement) {S : Finset Piece} (hS : Independent S) :
    Independent (S.image f.piece) := by
  intro s hs t ht hne he
  obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
  exact hS s₀ hs₀ t₀ ht₀ (fun h => hne (congrArg f.piece h)) ((f.meets s₀ t₀).mp he)

private lemma TriangleFree.image (f : Placement) {S : Finset Piece} (hS : TriangleFree S) :
    TriangleFree (S.image f.piece) := by
  intro s hs t ht u hu hst htu hus est etu eus
  obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
  exact hS s₀ hs₀ t₀ ht₀ u₀ hu₀ (fun h => hst (congrArg f.piece h))
    (fun h => htu (congrArg f.piece h)) (fun h => hus (congrArg f.piece h))
    ((f.meets s₀ t₀).mp est) ((f.meets t₀ u₀).mp etu) ((f.meets u₀ s₀).mp eus)

private lemma Proper.mono {S T : Finset Piece} {c : Piece → ℕ} (h : Proper T c)
    (hst : S ⊆ T) : Proper S c := by
  intro s hs t ht
  exact h s (hst hs) t (hst ht)

private lemma Proper.comap (f : Placement) {S : Finset Piece} {c : Piece → ℕ}
    (h : Proper (S.image f.piece) c) : Proper S (c ∘ f.piece) := by
  intro s hs t ht hne he
  exact h _ (Finset.mem_image_of_mem _ hs) _ (Finset.mem_image_of_mem _ ht)
    (fun he => hne (f.injective he)) ((f.meets s t).mpr he)

private lemma Piece.Bounded.weak {s : Piece} (hs : s.Bounded (3 / 4)) : s.WeakBounded := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro y hy
  have hx := hs.2.2.2 y hy
  exact ⟨hx.1, by linarith [hx.2]⟩

private structure Drawing where
  Index : Type
  finiteIndex : Fintype Index
  pieces : Finset Piece
  window : Index → Window
  members : Index → Finset Piece
  bounded : ∀ s ∈ pieces, s.WeakBounded
  basic : ∀ i, (window i).Basic
  separated : ∀ i j, i ≠ j → (window i).Separated (window j)
  subset : ∀ i, members i ⊆ pieces
  pierces : ∀ i s, s ∈ members i → (window i).Pierces s
  avoids : ∀ i s, s ∈ pieces → s ∉ members i → (window i).Avoids s
  independent : ∀ i, Independent (members i)
  triangleFree : TriangleFree pieces

attribute [local instance] Drawing.finiteIndex

private def Drawing.Narrow (D : Drawing) : Prop :=
  (∀ s ∈ D.pieces, s.Bounded (3 / 4)) ∧ ∀ i, (D.window i).right < 3 / 4

private def Drawing.Rich (D : Drawing) (k : ℕ) : Prop :=
  ∀ c : Piece → ℕ, Proper D.pieces c →
    ∃ i, k ≤ ((D.members i).image c).card

private def Drawing.diagonals (D : Drawing) : Finset Piece :=
  Finset.univ.image (fun i => (D.window i).diagonal)

private def Drawing.enriched (D : Drawing) : Finset Piece := D.pieces ∪ D.diagonals

private lemma Drawing.classify (D : Drawing) (i : D.Index) {s : Piece} (hs : s ∈ D.pieces) :
    (D.window i).Pierces s ∨ (D.window i).Avoids s := by
  by_cases h : s ∈ D.members i
  · exact Or.inl (D.pierces i s h)
  · exact Or.inr (D.avoids i s hs h)

private lemma Drawing.diag_adj (D : Drawing) (hD : D.Narrow) (i : D.Index)
    {s : Piece} (hs : s ∈ D.pieces) :
    (D.window i).diagonal.Meets s ↔ s ∈ D.members i := by
  constructor
  · intro h
    by_contra hn
    exact Window.diag_avoids (D.basic i) (D.avoids i s hs hn) h
  · intro h
    exact Window.diag_meets (D.basic i) (hD.1 s hs) (D.pierces i s h)

private lemma Drawing.diag_ne (D : Drawing) (hD : D.Narrow) (i : D.Index)
    {s : Piece} (hs : s ∈ D.pieces) : (D.window i).diagonal ≠ s := by
  intro he
  have hb := hD.1 s hs
  have hz : (D.window i).high ∈ Icc s.low s.high := by
    rw [← he]
    exact ⟨(D.basic i).2.2.2.2.1.le, le_rfl⟩
  have hx := (hb.2.2.2 _ hz).2
  rw [← he, Window.diag_high (D.basic i)] at hx
  linarith

private lemma Drawing.diagonals_independent (D : Drawing) : Independent D.diagonals := by
  intro s hs t ht hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
  exact Window.diags_disjoint (D.separated i j
    (fun h => hne (congrArg (fun i => (D.window i).diagonal) h)))

private lemma Drawing.enriched_triangleFree (D : Drawing) (hD : D.Narrow) :
    TriangleFree D.enriched := by
  apply D.triangleFree.attach D.diagonals_independent
  intro d hd s hs t ht hne hds hdt
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
  exact D.independent i s ((D.diag_adj hD i hs).mp hds)
    t ((D.diag_adj hD i ht).mp hdt) hne

private lemma Drawing.enriched_bounded (D : Drawing) :
    ∀ s ∈ D.enriched, s.WeakBounded := by
  intro s hs
  rcases Finset.mem_union.mp hs with hs | hs
  · exact D.bounded s hs
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact Window.diag_bounded (D.basic i)

private def Drawing.slices (D : Drawing) (hD : D.Narrow) (i : D.Index) : Slices (D.window i) :=
  Classical.choice (Window.slices_exist ⟨D.basic i, hD.2 i⟩)

private def Drawing.splitWindow (D : Drawing) (hD : D.Narrow) (i : D.Index × Bool) : Window :=
  if i.2 then (D.slices hD i.1).upper else (D.slices hD i.1).lower

private def Drawing.splitMembers (D : Drawing) (i : D.Index × Bool) : Finset Piece :=
  if i.2 then {(D.window i.1).diagonal} else D.members i.1

private lemma Drawing.split_basic (D : Drawing) (hD : D.Narrow) (i : D.Index × Bool) :
    (D.splitWindow hD i).Basic := by
  rcases i with ⟨i, b⟩
  cases b
  · exact (D.slices hD i).lower_basic
  · exact (D.slices hD i).upper_basic

private lemma Drawing.split_inside (D : Drawing) (hD : D.Narrow) (i : D.Index × Bool) :
    (D.splitWindow hD i).Inside (D.window i.1) := by
  rcases i with ⟨i, b⟩
  cases b
  · exact (D.slices hD i).lower_inside
  · exact (D.slices hD i).upper_inside

private lemma Drawing.split_separated (D : Drawing) (hD : D.Narrow)
    (i j : D.Index × Bool) (hij : i ≠ j) :
    (D.splitWindow hD i).Separated (D.splitWindow hD j) := by
  by_cases he : i.1 = j.1
  · rcases i with ⟨i, b⟩
    rcases j with ⟨j, c⟩
    dsimp at he
    subst j
    cases b <;> cases c
    · exact (hij rfl).elim
    · exact (D.slices hD i).separated
    · exact (D.slices hD i).separated.symm
    · exact (hij rfl).elim
  · exact Window.separated_inside (D.separated i.1 j.1 he)
      (D.split_inside hD i) (D.split_inside hD j)

private lemma Drawing.split_subset (D : Drawing) (i : D.Index × Bool) :
    D.splitMembers i ⊆ D.enriched := by
  rcases i with ⟨i, b⟩
  cases b
  · exact fun _ h => Finset.mem_union_left _ (D.subset i h)
  · intro s hs
    have he : s = (D.window i).diagonal := Finset.mem_singleton.mp hs
    subst s
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private lemma Drawing.split_pierces (D : Drawing) (hD : D.Narrow)
    (i : D.Index × Bool) {s : Piece} (hs : s ∈ D.splitMembers i) :
    (D.splitWindow hD i).Pierces s := by
  rcases i with ⟨i, b⟩
  cases b
  · exact Window.inherit_pierces (D.slices hD i).lower_inside
      (D.slices hD i).right_lower (D.pierces i s hs)
  · have he : s = (D.window i).diagonal := Finset.mem_singleton.mp hs
    subst s
    exact ⟨(D.slices hD i).upper_inside.1, (D.slices hD i).upper_inside.2,
      (D.slices hD i).high_diag⟩

private lemma Drawing.split_avoids (D : Drawing) (hD : D.Narrow)
    (i : D.Index × Bool) {s : Piece} (hs : s ∈ D.enriched)
    (hn : s ∉ D.splitMembers i) : (D.splitWindow hD i).Avoids s := by
  rcases Finset.mem_union.mp hs with hs | hs
  · rcases i with ⟨i, b⟩
    cases b
    · exact Window.inherit_avoids (D.slices hD i).lower_inside
        (D.slices hD i).left_lower (D.avoids i s hs hn)
    · intro y _ hy
      exact lt_trans ((hD.1 s hs).2.2.2 y hy).2 (D.slices hD i).upper_left
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    by_cases he : i.1 = j
    · rcases i with ⟨i, b⟩
      dsimp at he
      subst j
      cases b
      · intro y hy _
        exact (D.slices hD i).low_diag y hy
      · exact (hn (Finset.mem_singleton_self _)).elim
    · have hv := D.separated i.1 j he
      have hinside := D.split_inside hD i
      apply Window.avoids_of_vertical (q := D.window j)
      · rcases hv with hv | hv
        · exact Or.inl (lt_trans hinside.2 hv)
        · exact Or.inr (lt_trans hv hinside.1)
      · exact ⟨le_rfl, le_rfl⟩

private lemma Drawing.split_independent (D : Drawing) (i : D.Index × Bool) :
    Independent (D.splitMembers i) := by
  rcases i with ⟨i, b⟩
  cases b
  · exact D.independent i
  · exact Independent.singleton _

private def Drawing.split (D : Drawing) (hD : D.Narrow) : Drawing where
  Index := D.Index × Bool
  finiteIndex := inferInstance
  pieces := D.enriched
  window := D.splitWindow hD
  members := D.splitMembers
  bounded := D.enriched_bounded
  basic := D.split_basic hD
  separated := D.split_separated hD
  subset := D.split_subset
  pierces := fun i _ h => D.split_pierces hD i h
  avoids := fun i _ h hn => D.split_avoids hD i h hn
  independent := D.split_independent
  triangleFree := D.enriched_triangleFree hD

private lemma TriangleFree.biUnion {α : Type} (I : Finset α) (F : α → Finset Piece)
    (hF : ∀ i ∈ I, TriangleFree (F i))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ s ∈ F i, ∀ t ∈ F j, ¬s.Meets t) :
    TriangleFree (I.biUnion F) := by
  intro s hs t ht u hu hst htu hus est etu eus
  obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨j, hj, ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨l, hl, hu⟩ := Finset.mem_biUnion.mp hu
  have hij : i = j := by
    by_contra hn
    exact hdis i hi j hj hn s hs t ht est
  have hil : i = l := by
    by_contra hn
    exact hdis i hi l hl hn s hs u hu (Piece.meets_symm eus)
  subst j
  subst l
  exact hF i hi s hs t ht u hu hst htu hus est etu eus

private def Drawing.embedding (A : Drawing) (i : A.Index) : Placement :=
  (A.window i).placement (A.basic i)

private def Drawing.copies (A B : Drawing) : Finset Piece :=
  Finset.univ.biUnion (fun i => B.pieces.image (A.embedding i).piece)

private def Drawing.mergedPieces (A B : Drawing) : Finset Piece := A.pieces ∪ A.copies B

private def Drawing.mergedWindow (A B : Drawing) (i : A.Index × B.Index) : Window :=
  (A.embedding i.1).window (B.window i.2)

private def Drawing.mergedMembers (A B : Drawing) (i : A.Index × B.Index) : Finset Piece :=
  A.members i.1 ∪ (B.members i.2).image (A.embedding i.1).piece

private lemma Drawing.copy_mem (A B : Drawing) (i : A.Index) {s : Piece} (hs : s ∈ B.pieces) :
    (A.embedding i).piece s ∈ A.copies B := by
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩

private lemma Drawing.outer_inner_disjoint (A B : Drawing) (i : A.Index)
    {s t : Piece} (hs : s ∈ A.pieces) (ht : t ∈ B.pieces) :
    ¬s.Meets ((A.embedding i).piece t) := by
  exact Window.root_disjoint (A.basic i) (B.bounded t ht) (A.classify i hs)

private lemma Drawing.copy_disjoint (A B : Drawing) {i j : A.Index} (hij : i ≠ j)
    {s t : Piece} (hs : s ∈ B.pieces) (ht : t ∈ B.pieces) :
    ¬((A.embedding i).piece s).Meets ((A.embedding j).piece t) := by
  exact Window.roots_disjoint (A.basic i) (A.basic j) (A.separated i j hij)
    (B.bounded s hs) (B.bounded t ht)

private lemma Drawing.copies_triangleFree (A B : Drawing) : TriangleFree (A.copies B) := by
  apply TriangleFree.biUnion
  · intro i _
    exact B.triangleFree.image (A.embedding i)
  · intro i _ j _ hij s hs t ht
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    exact A.copy_disjoint B hij hs₀ ht₀

private lemma Drawing.merged_triangleFree (A B : Drawing) : TriangleFree (A.mergedPieces B) := by
  apply A.triangleFree.union (A.copies_triangleFree B)
  intro s hs t ht
  obtain ⟨i, _, ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
  exact A.outer_inner_disjoint B i hs ht₀

private lemma Drawing.merged_bounded (A B : Drawing) (hA : A.Narrow) :
    ∀ s ∈ A.mergedPieces B, s.Bounded (3 / 4) := by
  intro s hs
  rcases Finset.mem_union.mp hs with hs | hs
  · exact hA.1 s hs
  · obtain ⟨i, _, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
    exact Window.place_bounded ⟨A.basic i, hA.2 i⟩ (B.bounded s₀ hs₀)

private lemma Drawing.merged_inner (A B : Drawing) (hA : A.Narrow) (i : A.Index × B.Index) :
    (A.mergedWindow B i).Inner := by
  exact Window.place_inner ⟨A.basic i.1, hA.2 i.1⟩ (B.basic i.2)

private lemma Drawing.merged_inside (A B : Drawing) (i : A.Index × B.Index) :
    (A.mergedWindow B i).Inside (A.window i.1) := by
  exact Window.place_inside (A.basic i.1) (B.basic i.2)

private lemma Drawing.merged_left (A B : Drawing) (i : A.Index × B.Index) :
    (A.window i.1).left < (A.mergedWindow B i).left := by
  have h := B.basic i.2
  exact (Window.place_x_bounds (A.basic i.1) ⟨h.1, (lt_trans h.2.1 h.2.2.1).le⟩).1

private lemma Drawing.merged_right (A B : Drawing) (i : A.Index × B.Index) :
    (A.mergedWindow B i).right ≤ (A.window i.1).right := by
  have h := B.basic i.2
  exact (Window.place_x_bounds (A.basic i.1) ⟨lt_trans h.1 h.2.1, h.2.2.1.le⟩).2

private lemma Drawing.merged_separated (A B : Drawing) (i j : A.Index × B.Index) (hij : i ≠ j) :
    (A.mergedWindow B i).Separated (A.mergedWindow B j) := by
  by_cases he : i.1 = j.1
  · have hn : i.2 ≠ j.2 := fun h => hij (Prod.ext he h)
    have ht := (A.embedding i.1).separated (B.separated i.2 j.2 hn)
    simpa only [Drawing.mergedWindow, he] using ht
  · exact Window.separated_inside (A.separated i.1 j.1 he)
      (A.merged_inside B i) (A.merged_inside B j)

private lemma Drawing.merged_subset (A B : Drawing) (i : A.Index × B.Index) :
    A.mergedMembers B i ⊆ A.mergedPieces B := by
  intro s hs
  rcases Finset.mem_union.mp hs with hs | hs
  · exact Finset.mem_union_left _ (A.subset i.1 hs)
  · obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_union_right _ (A.copy_mem B i.1 (B.subset i.2 hs₀))

private lemma Drawing.merged_pierces (A B : Drawing) (i : A.Index × B.Index)
    {s : Piece} (hs : s ∈ A.mergedMembers B i) : (A.mergedWindow B i).Pierces s := by
  rcases Finset.mem_union.mp hs with hs | hs
  · exact Window.inherit_pierces (A.merged_inside B i) (A.merged_right B i)
      (A.pierces i.1 s hs)
  · obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
    exact (A.embedding i.1).pierces (B.pierces i.2 s₀ hs₀)

private lemma Drawing.merged_avoids (A B : Drawing) (i : A.Index × B.Index)
    {s : Piece} (hs : s ∈ A.mergedPieces B) (hn : s ∉ A.mergedMembers B i) :
    (A.mergedWindow B i).Avoids s := by
  rcases Finset.mem_union.mp hs with hs | hs
  · have hnm : s ∉ A.members i.1 := fun h => hn (Finset.mem_union_left _ h)
    exact Window.inherit_avoids (A.merged_inside B i) (A.merged_left B i).le
      (A.avoids i.1 s hs hnm)
  · obtain ⟨j, _, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
    by_cases he : i.1 = j
    · subst j
      have hnm : s₀ ∉ B.members i.2 := fun h => hn
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      exact (A.embedding i.1).avoids (B.avoids i.2 s₀ hs₀ hnm)
    · apply Window.avoids_of_vertical (q := A.window j)
      · have hv := A.separated i.1 j he
        have hi := A.merged_inside B i
        rcases hv with hv | hv
        · exact Or.inl (lt_trans hi.2 hv)
        · exact Or.inr (lt_trans hv hi.1)
      · have hb := B.bounded s₀ hs₀
        exact ⟨(Window.place_y_bounds (A.basic j)
          ⟨hb.1, lt_trans hb.2.1 hb.2.2.1⟩).1.le,
          (Window.place_y_bounds (A.basic j)
          ⟨lt_trans hb.1 hb.2.1, hb.2.2.1⟩).2.le⟩

private lemma Drawing.merged_independent (A B : Drawing) (i : A.Index × B.Index) :
    Independent (A.mergedMembers B i) := by
  apply (A.independent i.1).union ((B.independent i.2).image (A.embedding i.1))
  intro s hs t ht
  obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
  exact A.outer_inner_disjoint B i.1 (A.subset i.1 hs) (B.subset i.2 ht₀)

private def Drawing.merge (A B : Drawing) (hA : A.Narrow) : Drawing where
  Index := A.Index × B.Index
  finiteIndex := inferInstance
  pieces := A.mergedPieces B
  window := A.mergedWindow B
  members := A.mergedMembers B
  bounded := fun _ h => (A.merged_bounded B hA _ h).weak
  basic := fun i => (A.merged_inner B hA i).1
  separated := A.merged_separated B
  subset := A.merged_subset B
  pierces := fun i _ h => A.merged_pierces B i h
  avoids := fun i _ h hn => A.merged_avoids B i h hn
  independent := A.merged_independent B
  triangleFree := A.merged_triangleFree B

private lemma Drawing.merge_narrow (A B : Drawing) (hA : A.Narrow) : (A.merge B hA).Narrow := by
  exact ⟨A.merged_bounded B hA, fun i => (A.merged_inner B hA i).2⟩

private lemma palette_growth {a b : Finset ℕ} {d k : ℕ}
    (ha : k ≤ a.card) (hb : k ≤ b.card) (hd : d ∉ b) :
    k + 1 ≤ (a ∪ b).card ∨ k + 1 ≤ (insert d a).card := by
  by_cases h : k + 1 ≤ (a ∪ b).card
  · exact Or.inl h
  · have hu : (a ∪ b).card ≤ k := Nat.le_of_lt_succ (lt_of_not_ge h)
    have ea : a = a ∪ b := Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (le_trans hu ha)
    have eb : b = a ∪ b := Finset.eq_of_subset_of_card_le
      Finset.subset_union_right (le_trans hu hb)
    have hda : d ∉ a := by
      rw [ea, ← eb]
      exact hd
    rw [Finset.card_insert_of_notMem hda]
    exact Or.inr (Nat.add_le_add_right ha 1)

private lemma Drawing.raise_rich (A : Drawing) (hA : A.Narrow) {k : ℕ} (hk : A.Rich k) :
    (A.merge (A.split hA) hA).Rich (k + 1) := by
  intro c hc
  have houter : Proper A.pieces c := hc.mono Finset.subset_union_left
  obtain ⟨i, hi⟩ := hk c houter
  let f := A.embedding i
  have hcopy : Proper (A.split hA).pieces (c ∘ f.piece) := by
    apply Proper.comap f
    apply hc.mono
    intro s hs
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hs⟩)
  have hinner : Proper A.pieces (c ∘ f.piece) := hcopy.mono Finset.subset_union_left
  obtain ⟨j, hj⟩ := hk _ hinner
  have hd : c (f.piece (A.window j).diagonal) ∉ (A.members j).image (c ∘ f.piece) := by
    intro h
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
    have hds := (A.diag_adj hA j (A.subset j hs)).mpr hs
    have hne := A.diag_ne hA j (A.subset j hs)
    have hmemd : (A.window j).diagonal ∈ (A.split hA).pieces :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hmems : s ∈ (A.split hA).pieces := Finset.mem_union_left _ (A.subset j hs)
    exact hcopy _ hmemd _ hmems hne hds he.symm
  rcases palette_growth hi hj hd with h | h
  · refine ⟨(i, (j, false)), ?_⟩
    change k + 1 ≤ ((A.members i ∪ (A.members j).image f.piece).image c).card
    rw [Finset.image_union, Finset.image_image]
    exact h
  · refine ⟨(i, (j, true)), ?_⟩
    change k + 1 ≤ ((A.members i ∪
      ({(A.window j).diagonal} : Finset Piece).image f.piece).image c).card
    simpa only [Finset.image_union, Finset.image_image, Finset.image_singleton,
      Finset.union_singleton, Finset.image_insert, Function.comp_apply] using h

private def firstPiece : Piece := ⟨0, 1 / 2, 1 / 4, 3 / 4⟩

private def firstWindow : Window := ⟨1 / 8, 1 / 4, 3 / 8, 5 / 8⟩

private lemma firstPiece_bounded : firstPiece.Bounded (3 / 4) := by
  norm_num [Piece.Bounded, firstPiece, Piece.x]

private lemma firstWindow_basic : firstWindow.Basic := by
  norm_num [Window.Basic, firstWindow]

private lemma firstWindow_pierces : firstWindow.Pierces firstPiece := by
  norm_num [Window.Pierces, firstWindow, firstPiece, Piece.x]

private def firstDrawing : Drawing where
  Index := Unit
  finiteIndex := inferInstance
  pieces := {firstPiece}
  window := fun _ => firstWindow
  members := fun _ => {firstPiece}
  bounded := by
    intro s hs
    have he := Finset.mem_singleton.mp hs
    subst s
    exact firstPiece_bounded.weak
  basic := fun _ => firstWindow_basic
  separated := fun i j h => (h (Subsingleton.elim i j)).elim
  subset := fun _ => Finset.Subset.refl _
  pierces := by
    intro _ s hs
    have he := Finset.mem_singleton.mp hs
    subst s
    exact firstWindow_pierces
  avoids := fun _ _ h hn => (hn h).elim
  independent := fun _ => Independent.singleton _
  triangleFree := TriangleFree.singleton _

private lemma firstDrawing_narrow : firstDrawing.Narrow := by
  constructor
  · intro s hs
    have he : s = firstPiece := Finset.mem_singleton.mp hs
    subst s
    exact firstPiece_bounded
  · intro i
    change (1 / 4 : ℝ) < 3 / 4
    norm_num

private lemma firstDrawing_rich : firstDrawing.Rich 1 := by
  intro c _
  refine ⟨(), ?_⟩
  change 1 ≤ (({firstPiece} : Finset Piece).image c).card
  rw [Finset.image_singleton, Finset.card_singleton]

private lemma rich_drawing_exists (n : ℕ) : ∃ D : Drawing, D.Narrow ∧ D.Rich (n + 1) := by
  induction n with
  | zero => exact ⟨firstDrawing, firstDrawing_narrow, firstDrawing_rich⟩
  | succ n ih =>
    obtain ⟨D, hD, hr⟩ := ih
    exact ⟨D.merge (D.split hD) hD, D.merge_narrow _ hD, D.raise_rich hD hr⟩

/-- For every `k`, some finite family of nondegenerate closed line segments in the real plane has
a triangle-free intersection graph that is not `k`-colorable. This is Pawlik et al.,
arXiv:1209.1595v1, Theorem 1, which states it for positive `k`; the case `k = 0` (a nonempty
family) is included here. -/
public theorem exists_cliqueFree_intersectionGraph_not_colorable (k : ℕ) :
    ∃ S : Finset (Set (ℝ × ℝ)),
      (∀ s ∈ S, ∃ a b : ℝ × ℝ, a ≠ b ∧ s = segment ℝ a b) ∧
      (intersectionGraph (fun s : S => s.val)).CliqueFree 3 ∧
      ¬(intersectionGraph (fun s : S => s.val)).Colorable k := by
  classical
  obtain ⟨D, _, hrich⟩ := rich_drawing_exists k
  let S := D.pieces.image Piece.points
  refine ⟨S, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(p.x p.low, p.low), (p.x p.high, p.high), ?_,
      p.points_segment (D.bounded p hp).2.1⟩
    intro he
    exact (ne_of_lt (D.bounded p hp).2.1) (congrArg Prod.snd he)
  · intro T hT
    obtain ⟨s, t, u, hst, hsu, htu, _⟩ := is3Clique_iff.mp hT
    rw [intersectionGraph_adj] at hst hsu htu
    obtain ⟨a, ha, hsa⟩ := Finset.mem_image.mp s.property
    obtain ⟨b, hb, htb⟩ := Finset.mem_image.mp t.property
    obtain ⟨d, hd, hud⟩ := Finset.mem_image.mp u.property
    have hne (v w : S) (p q : Piece) (hp : p.points = v.val) (hq : q.points = w.val)
        (h : v ≠ w) : p ≠ q :=
      fun he => h (Subtype.ext (hp.symm.trans ((congrArg Piece.points he).trans hq)))
    apply D.triangleFree a ha b hb d hd (hne s t a b hsa htb hst.1) (hne t u b d htb hud htu.1)
      (hne u s d a hud hsa hsu.1.symm)
    · exact Piece.meets_iff.mpr (by simpa only [hsa, htb] using hst.2)
    · exact Piece.meets_iff.mpr (by simpa only [htb, hud] using htu.2)
    · exact Piece.meets_symm (Piece.meets_iff.mpr (by simpa only [hsa, hud] using hsu.2))
  · intro hc
    obtain ⟨c, hc⟩ := (colorable_iff_exists_bdd_nat_coloring k).mp hc
    let color : Piece → ℕ := fun s =>
      if hs : s ∈ D.pieces then c ⟨s.points, Finset.mem_image_of_mem _ hs⟩ else 0
    have hproper : Proper D.pieces color := by
      intro s hs t ht hne he hcolor
      have hpne : s.points ≠ t.points := fun h =>
        hne (Piece.points_injective (D.bounded s hs).2.1 (D.bounded t ht).2.1 h)
      exact c.valid (intersectionGraph_adj.mpr
        ⟨fun h => hpne (congrArg Subtype.val h), Piece.meets_iff.mp he⟩)
        (by simpa only [color, dite_eq_left hs, dite_eq_left ht] using hcolor)
    obtain ⟨i, hi⟩ := hrich color hproper
    have hsub : (D.members i).image color ⊆ Finset.range k := by
      intro a ha
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_range.mpr
      have hsD := D.subset i hs
      simpa only [color, dite_eq_left hsD] using hc ⟨s.points, Finset.mem_image_of_mem _ hsD⟩
    have hbound := Finset.card_le_card hsub
    rw [Finset.card_range] at hbound
    exact Nat.not_succ_le_self _ (le_trans hi hbound)

end

end SimpleGraph
