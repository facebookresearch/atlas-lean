/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Tiles
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.TileDrawing
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The interior cell of the array

The drawing consists of square pieces in rows. A joint on a square
boundary is a wire vertex. Every segment of a piece has at least one
endpoint in the open square, so any meeting between distinct squares
must be at an endpoint of both segments. This proof works at every
integer offset of the drawing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Tiles

open Spin Boundary
open PartitionIntoCliquesCubicPlanar.Hardness (realPt)

local notation "V" => ℝ × ℝ

/-- Translate an arc by an integer vector. -/
def move (v : Z) (e : Arc) : Arc := (v + e.1, v + e.2)

/-- Two arcs without a shared endpoint. -/
def Separate (a b : Arc) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

/-- Interpret a grid point in the Euclidean plane. -/
abbrev pt (p : Z) : V := PartitionIntoCliquesCubicPlanar.Hardness.realPt p

/-- The closed segment represented by an arc. -/
def trace (e : Arc) := segment ℝ (pt e.1) (pt e.2)

variable {a b : Arc} {l : List Arc} {v w : Z} {z : V}

open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment) in
private theorem avoid (v : Z) (h : misses a b = true) :
    Disjoint (trace (move v a)) (trace (move v b)) := by
  have eq (p : Z) : turn (pt (v + a.1)) (pt (v + a.2)) (pt (v + p)) = (side a p : ℝ) := by
    simp [side, MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted.cross,
      turn_eq, term, pt, realPt]
    ring
  have h' : (0 : ℝ) < (side a b.1 : ℝ) * side a b.2 := by
    exact_mod_cast (of_decide_eq_true h : 0 < side a b.1 * side a b.2)
  rw [← eq, ← eq] at h'
  rw [trace, trace, ← segment_eq_segment, ← segment_eq_segment, Set.disjoint_iff_inter_eq_empty]
  exact Set.eq_empty_of_subset_empty
    (MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung.segment_sep _ _ _ _ h')

private def value (k : Bool) (p : Z) := if k then p.1 else p.2
private def coord (k : Bool) (p : V) := if k then p.1 else p.2

private theorem between (k : Bool) (hz : z ∈ trace a) :
    (min (value k a.1) (value k a.2) : ℤ) ≤ coord k z ∧
    coord k z ≤ (max (value k a.1) (value k a.2) : ℤ) ∧
    (z = pt a.1 ∨ z = pt a.2 ∨ value k a.1 = value k a.2 ∨
      (min (value k a.1) (value k a.2) : ℤ) < coord k z ∧
      coord k z < (max (value k a.1) (value k a.2) : ℤ)) := by
  obtain ⟨t, u, ht, hu, hs, rfl⟩ := hz
  have he : coord k (t • pt a.1 + u • pt a.2) =
      t * (value k a.1 : ℝ) + u * (value k a.2 : ℝ) := by
    cases k <;> simp [coord, pt, realPt, value]
  rw [he, Int.cast_min, Int.cast_max]
  rcases ht.eq_or_lt with ht | ht
  · rw [← ht, zero_add] at hs
    simp [← ht, hs]
  rcases hu.eq_or_lt with hu | hu
  · rw [← hu, add_zero] at hs
    simp [← hu, hs]
  rcases lt_trichotomy (value k a.1 : ℝ) (value k a.2 : ℝ) with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    refine ⟨?_, ?_, .inr (.inr (.inr ⟨?_, ?_⟩))⟩ <;>
      nlinarith [congrArg (fun t => t * (value k a.1 : ℝ)) hs,
        congrArg (fun t => t * (value k a.2 : ℝ)) hs]
  · have h' : value k a.1 = value k a.2 := by exact_mod_cast h
    simp [h', ← add_mul, hs]
  · rw [min_eq_right h.le, max_eq_left h.le]
    refine ⟨?_, ?_, .inr (.inr (.inr ⟨?_, ?_⟩))⟩ <;>
      nlinarith [congrArg (fun t => t * (value k a.1 : ℝ)) hs,
        congrArg (fun t => t * (value k a.2 : ℝ)) hs]

private theorem barrier (k : Bool) (h : Separate a b)
    (h₁ : max (value k a.1) (value k a.2) ≤ min (value k b.1) (value k b.2))
    (h₂ : max (value k a.1) (value k a.2) = min (value k b.1) (value k b.2) →
      value k a.1 ≠ value k a.2 ∧ value k b.1 ≠ value k b.2) :
    Disjoint (trace a) (trace b) := by
  apply Set.disjoint_left.mpr
  intro z ha hb
  obtain ⟨_, hle, hx⟩ := between k ha
  obtain ⟨hge, _, hy⟩ := between k hb
  have hu := hge.trans hle
  have he := le_antisymm h₁ (by exact_mod_cast hu)
  rw [he] at hle hx
  have hpt {x y : Z} (h : pt x = pt y) : x = y := by simpa [pt, realPt, Prod.ext_iff] using h
  have hx' := h₂ he
  rcases hx with hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy
    · exact h.1 (hpt (hx.symm.trans hy))
    · exact h.2.1 (hpt (hx.symm.trans hy))
    · exact hx'.2 hy
    · exact hy.1.not_ge hle
  · rcases hy with hy | hy | hy | hy
    · exact h.2.2.1 (hpt (hx.symm.trans hy))
    · exact h.2.2.2 (hpt (hx.symm.trans hy))
    · exact hx'.2 hy
    · exact hy.1.not_ge hle
  · exact hx'.1 hx
  · exact hx.2.not_ge hge

private theorem Separate.symm (h : Separate a b) : Separate b a :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

private theorem same_square (h : Separate (move v a) (move v b))
    (hc : checkPair a b = true) : Disjoint (trace (move v a)) (trace (move v b)) := by
  have gap {x y : Arc} (hs : Separate (move v x) (move v y)) (k : Bool)
      (h : max (value k x.1) (value k x.2) < min (value k y.1) (value k y.2)) :
      Disjoint (trace (move v x)) (trace (move v y)) := by
    apply barrier k hs
    · cases k <;> simp only [move, value, Prod.fst_add, Prod.snd_add, Bool.false_eq_true,
        ↓reduceIte] at * <;> omega
    · intro eq
      cases k <;> simp only [move, value, Prod.fst_add, Prod.snd_add, Bool.false_eq_true,
        ↓reduceIte] at * <;> omega
  have hs : Separate a b := by simpa [Separate, move] using h
  simp only [checkPair, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with (((((((g | g) | g | g) | e) | e) | e) | e) | hm) | hm
  · exact gap h true g
  · exact (gap h.symm true g).symm
  · exact gap h false g
  · exact (gap h.symm false g).symm
  · exact False.elim (hs.1 e)
  · exact False.elim (hs.2.1 e)
  · exact False.elim (hs.2.2.1 e)
  · exact False.elim (hs.2.2.2 e)
  · exact avoid _ hm
  · exact (avoid _ hm).symm

private theorem inside (hl : clear l = true) (ha : a ∈ l) (hb : b ∈ l)
    (h : Separate (move v a) (move v b)) : Disjoint (trace (move v a)) (trace (move v b)) := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    obtain ⟨he, hl⟩ := Bool.and_eq_true _ _ |>.mp hl
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact False.elim (h.1 rfl)
    · exact same_square h (List.all_eq_true.mp he _ hb')
    · exact (same_square h.symm (List.all_eq_true.mp he _ ha')).symm
    · exact ih hl ha' hb'

private theorem different (h : Separate (move v a) (move w b)) (ha : fits a = true)
    (hb : fits b = true) (k : Bool) (hw : value k v + 20000 ≤ value k w) :
    Disjoint (trace (move v a)) (trace (move w b)) := by
  simp only [fits, decide_eq_true_eq, max_le_iff, max_lt_iff, abs_le, abs_lt] at ha hb
  apply barrier k h <;> cases k <;>
    simp only [value, move, Prod.fst_add, Prod.snd_add, Bool.false_eq_true, ↓reduceIte] at * <;>
    omega

/-- Assign a glyph to every pair of natural row and column indices. -/
abbrev Pattern := ℕ → ℕ → Glyph

/-- Place the center of the square in row `i` and column `j` at spacing
20000 from its immediate neighbors. -/
def base (v : Z) (i j : ℕ) : Z := (v.1 + 20000 * j, v.2 - 20000 * i)

/-- A segment in one of the translated pieces of a pattern. -/
def Drawn (p : Pattern) (v : Z) (e : Arc) :=
  ∃ i j, ∃ a ∈ arcs (tile (p i j)), move (base v i j) a = e

private theorem local_ok (g : Glyph) :
    (arcs (tile g)).all fits = true ∧ clear (arcs (tile g)) = true := by
  have h := checked g
  simp only [check, geometry, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.2⟩

/-- Arbitrary patterns of the checked pieces have disjoint closed
segments whenever the endpoints are distinct across the two segments. -/
theorem apart {p : Pattern} (ha : Drawn p v a) (hb : Drawn p v b) (h : Separate a b) :
    Disjoint (trace a) (trace b) := by
  obtain ⟨i, j, e, he, rfl⟩ := ha
  obtain ⟨r, s, f, hf, rfl⟩ := hb
  have hx := List.all_eq_true.mp (local_ok (p i j)).1 e he
  have hy := List.all_eq_true.mp (local_ok (p r s)).1 f hf
  rcases lt_trichotomy i r with h₁ | rfl | h₁
  · exact (different h.symm hy hx false (by simp [value, base]; omega)).symm
  · rcases lt_trichotomy j s with h₂ | rfl | h₂
    · exact different h hx hy true (by simp [value, base]; omega)
    · exact inside (local_ok _).2 he hf h
    · exact (different h.symm hy hx true (by simp [value, base]; omega)).symm
  · exact different h hx hy false (by simp [value, base]; omega)

open Shape

/-- The interior pattern in row order. In the table, `o n` skips `n`
blank squares, `I` and `h` carry single bundles vertically and horizontally,
and `a` through `d` turn a bundle. Capitals `A` through `D` turn two bundles.
Each variable occupies two rows of switches (`plain`, `up`, and `dn`).
Between successive switches, `F` gives two binary disks, and `pair` carries
the two bundles at the ends of the rows. The remaining symbols mark the
clause disks. The flags select attachment positions at the data pin and
the north input. -/
def rows (live neg : Bool) : List (List Glyph) :=
  let o := fun n => List.replicate n (blank, east)
  let a := [(Shape.turn, east)]
  let b := [(Shape.turn, north)]
  let c := [(Shape.turn, west)]
  let d := [(Shape.turn, south)]
  let A := [(elbow, east)]
  let B := [(elbow, north)]
  let C := [(elbow, west)]
  let D := [(elbow, south)]
  let I := [(bar, north)]
  let h := [(bar, east)]
  let plain := [(s4, east)]
  let up := [(s5, east)]
  let dn := [(s5, west)]
  let pair := [(parallel, east)]
  let F := [(twin, east)]
  let P := [(d1, west)]
  let T := [(d2, east)]
  let L := [(d2, north)]
  let U := [(d3, east)]
  let Y := [(d3, west)]
  [ [o 4, L, o 3, L, o 115].flatten,
    [o 4, I, o 3, I, o 79, P, o 35].flatten,
    [o 4, a, c, o 1, d, b, o 79, I, o 35].flatten,
    [o 1, D, pair, plain, F, up, F, up, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, C, I, o 35].flatten,
    (if neg then
       [o 1, A, F, plain, F, dn, F, dn, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, dn, F, dn, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, dn, F, dn, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, dn, F, dn, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        dn, F, dn, F, plain, pair, B, I, o 35].flatten
     else
       [o 1, A, F, plain, F, dn, F, dn, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, dn, F, dn, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, dn, F, dn, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, dn, F, dn, F, plain, F, plain, F, plain, F, plain, F, plain, F, dn, F,
        plain, F, plain, F, dn, pair, B, I, o 35].flatten),
    (if neg then
       [o 4, d, b, o 1, a, c, o 11, d, b, o 1, a, c, o 19, d, b, o 1, a, c, o 15, d,
        b, o 1, a, c, o 11, d, b, o 1, a, c, o 3, I, o 35].flatten
     else
       [o 4, d, b, o 1, a, c, o 11, d, b, o 1, a, c, o 19, d, b, o 1, a, c, o 15, d,
        b, o 1, a, c, o 10, a, c, o 3, d, b, o 2, I, o 35].flatten),
    [o 4, I, o 3, I, o 11, I, o 3, I, o 19, I, o 3, I, o 15, I, o 3, a, T, h, h, h,
        h, h, h, c, o 3, I, o 3, I, o 3, I, o 35].flatten,
    [o 4, I, o 3, I, o 11, I, o 3, a, T, h, h, h, h, h, h, c, o 11, I, o 3, I,
        o 15, I, o 11, I, o 3, I, o 3, I, o 3, I, o 35].flatten,
    [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 3, a, T, h, h, h, h, h, h, h, h,
        h, h, c, o 3, I, o 11, I, o 3, I, o 3, I, o 3, I, o 35].flatten,
    (if live then
       [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 15, I, o 3, I, o 11, I, o 3, I,
        o 3, I, o 3, a, c, o 34].flatten
     else
       [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 15, I, o 3, I, o 11, I, o 3, I,
        o 3, I, o 2, d, b, o 35].flatten),
    (if live then
       [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 15, I, o 3, I, o 11, I, o 3, I,
        o 3, I, D, pair, plain, F, up, F, plain, F, plain, F, plain, F, plain, F, C,
        o 24].flatten
     else
       [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 15, I, o 3, I, o 11, I, o 3, I,
        o 3, I, D, pair, up, F, plain, F, plain, F, plain, F, plain, F, plain, F, C,
        o 24].flatten),
    [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 15, I, o 3, I, o 11, I, o 3, I,
        o 3, I, A, F, plain, F, dn, F, plain, F, plain, F, dn, F, plain, pair, B,
        o 24].flatten,
    [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 15, I, o 3, I, o 11, I, o 3, I,
        o 3, I, o 3, d, b, o 5, a, c, o 27].flatten,
    [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 15, I, o 3, I, o 11, I, o 3, I,
        o 3, a, h, h, h, U, h, h, h, c, o 3, I, o 27].flatten,
    [o 4, I, o 3, I, o 11, I, o 11, I, o 11, I, o 15, I, o 3, I, o 11, I, o 3, a,
        T, h, h, h, h, h, h, c, o 3, I, o 3, I, o 27].flatten,
    [o 4, I, o 3, a, T, h, h, h, h, h, h, c, o 3, I, o 11, I, o 11, I, o 15, I,
        o 3, I, o 11, I, o 11, I, o 3, I, o 3, I, o 27].flatten,
    [o 4, I, o 11, I, o 3, I, o 11, I, o 11, I, o 15, I, o 3, a, h, h, h, Y, h, h,
        h, c, o 3, I, o 11, I, o 3, I, o 3, I, o 27].flatten,
    [o 4, I, o 11, I, o 3, a, h, h, h, Y, h, h, h, c, o 3, I, o 11, I, o 15, I,
        o 7, I, o 3, I, o 3, I, o 11, I, o 3, I, o 3, I, o 27].flatten,
    [o 4, I, o 11, I, o 7, I, o 3, I, o 3, I, o 11, I, o 15, I, o 7, I, o 2, d, b,
        o 3, a, c, o 10, I, o 3, I, o 3, I, o 27].flatten,
    [o 4, I, o 11, I, o 7, I, o 3, I, o 3, I, o 11, I, o 15, I, o 7, I, D, pair,
        up, F, plain, F, plain, F, up, F, plain, F, plain, F, plain, F, plain, F, C,
        I, o 3, I, o 3, I, o 27].flatten,
    [o 4, I, o 11, I, o 7, I, o 3, I, o 3, I, o 11, I, o 15, I, o 7, I, A, F, dn,
        F, plain, F, plain, F, plain, F, plain, F, dn, F, dn, F, plain, pair, B, I,
        o 3, I, o 3, I, o 27].flatten,
    [o 4, I, o 11, I, o 7, I, o 3, I, o 3, I, o 11, I, o 15, I, o 7, I, o 2, a, c,
        o 7, d, b, o 1, a, c, o 3, I, o 3, I, o 3, I, o 27].flatten,
    [o 4, I, o 11, I, o 7, I, o 3, I, o 3, I, o 11, I, o 15, I, o 7, I, o 3, I,
        o 7, I, o 3, I, o 3, I, o 3, I, o 3, a, T, h, h, c, o 23].flatten,
    [o 4, I, o 11, I, o 7, I, o 2, d, b, o 3, a, c, o 10, I, o 15, I, o 7, I, o 3,
        I, o 7, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 4, I, o 11, I, o 7, I, D, pair, up, F, plain, F, plain, F, up, F, plain, F,
        plain, F, plain, F, plain, F, C, I, o 15, I, o 7, I, o 3, I, o 7, I, o 3, I,
        o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 4, I, o 11, I, o 7, I, A, F, dn, F, plain, F, plain, F, plain, F, plain, F,
        dn, F, dn, F, plain, pair, B, I, o 15, I, o 7, I, o 3, I, o 7, I, o 3, I, o 3,
        I, o 3, I, o 7, I, o 23].flatten,
    [o 4, I, o 11, I, o 7, I, o 2, a, c, o 7, d, b, o 1, a, c, o 3, I, o 15, I,
        o 7, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 4, I, o 11, I, o 7, I, o 3, I, o 7, I, o 3, I, o 3, I, o 15, I, o 7, I, o 3,
        a, T, h, h, c, o 3, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 4, I, o 11, I, o 7, I, o 3, I, o 7, I, o 3, I, o 3, a, h, h, h, h, h, h, h,
        Y, h, h, h, c, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 3, I, o 3, I, o 7, I,
        o 23].flatten,
    [o 4, a, h, h, h, Y, h, h, h, c, o 3, I, o 7, I, o 3, I, o 7, I, o 3, I, o 11,
        I, o 3, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 3, I, o 3, I, o 7, I,
        o 23].flatten,
    [o 8, I, o 3, I, o 3, I, o 7, I, o 3, a, T, h, h, c, o 3, I, o 3, I, o 11, I,
        o 3, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, o 3, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 11, I, o 2, d, b,
        o 3, a, c, o 5, d, b, o 7, a, c, o 2, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, o 3, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 11, I, D, pair, up,
        F, plain, F, plain, F, up, F, plain, F, plain, F, up, F, plain, F, plain, F,
        plain, F, plain, F, up, F, C, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, o 3, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 11, I, A, F, dn, F,
        plain, F, plain, F, plain, F, plain, F, dn, F, dn, F, plain, F, plain, F,
        plain, F, plain, F, plain, pair, B, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, o 3, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 11, I, o 2, a, c,
        o 7, d, b, o 1, a, c, o 11, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, o 2, d, b, o 3, a, c, o 5, d, b, o 7, a, c, o 2, I, o 3, I, o 11, I,
        o 3, I, o 7, I, o 3, I, o 11, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, D, pair, up, F, plain, F, plain, F, up, F, plain, F, plain, F, up, F,
        plain, F, plain, F, plain, F, plain, F, up, F, C, I, o 3, I, o 11, I, o 3, I,
        o 7, I, o 3, I, o 11, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, A, F, dn, F, plain, F, plain, F, plain, F, plain, F, dn, F, dn, F,
        plain, F, plain, F, plain, F, plain, F, plain, pair, B, I, o 3, I, o 11, I,
        o 3, I, o 7, I, o 3, I, o 11, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, o 2, a, c, o 7, d, b, o 1, a, c, o 11, I, o 3, I, o 11, I, o 3, I,
        o 7, I, o 3, I, o 11, I, o 3, I, o 3, I, o 3, I, o 7, I, o 23].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 3, I, o 11, I, o 3, I, o 7, I, o 3,
        I, o 11, I, o 3, I, o 3, a, c, o 1, d, b, o 7, a, c, o 22].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 3, I, o 11, I, o 3, I, o 7, I, o 3,
        I, o 11, I, o 3, I, D, pair, plain, F, up, F, up, F, plain, F, plain, F,
        plain, F, plain, F, up, F, plain, F, plain, F, plain, F, plain, F, C, o 12].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 3, I, o 11, I, o 3, I, o 7, I, o 3,
        I, o 11, I, o 3, I, A, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, dn, F, dn, F, plain, pair, B, o 12].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 3, I, o 11, I, o 3, I, o 7, I, o 3,
        I, o 11, I, o 3, I, o 19, d, b, o 1, a, c, o 15].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 3, I, o 11, I, o 3, I, o 7, I, o 3,
        I, o 11, I, o 3, a, T, h, h, h, h, h, h, h, h, h, h, h, h, h, h, c, o 3, I,
        o 3, I, o 15].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 3, a, T, h, h, h, h, h, h, c, o 3,
        I, o 3, I, o 7, I, o 3, I, o 11, I, o 19, I, o 3, I, o 3, I, o 15].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 11, I, o 3, I, o 3, I, o 7, I, o 3,
        I, o 11, a, h, h, h, Y, h, h, h, h, h, h, h, h, h, h, h, c, o 3, I, o 3, I,
        o 3, I, o 15].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 11, I, o 3, I, o 3, I, o 7, I, o 3,
        a, T, h, h, h, h, h, h, c, o 7, I, o 11, I, o 3, I, o 3, I, o 3, I, o 15].flatten,
    [o 8, I, o 3, I, o 7, I, o 3, I, o 11, I, o 11, I, o 3, I, o 3, a, T, h, h, c,
        o 3, I, o 11, I, o 7, I, o 11, I, o 3, I, o 3, I, o 3, I, o 15].flatten,
    [o 8, I, o 3, a, T, h, h, c, o 3, I, o 3, I, o 11, I, o 11, I, o 3, I, o 7, I,
        o 3, I, o 11, I, o 7, I, o 11, I, o 3, I, o 3, I, o 3, I, o 15].flatten,
    [o 8, I, o 7, I, o 3, I, o 3, a, T, h, h, h, h, h, h, c, o 3, I, o 11, I, o 3,
        I, o 7, I, o 3, I, o 11, I, o 7, I, o 11, I, o 3, I, o 3, I, o 3, I, o 15].flatten,
    [o 8, I, o 7, I, o 3, I, o 11, I, o 3, a, h, h, h, Y, h, h, h, c, o 3, I, o 3,
        I, o 7, I, o 3, I, o 11, I, o 7, I, o 11, I, o 3, I, o 3, I, o 3, I, o 15].flatten,
    [o 8, I, o 7, I, o 3, I, o 11, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7, I, o 3,
        a, h, h, h, Y, h, h, h, c, o 3, I, o 7, I, o 11, I, o 3, I, o 3, I, o 3, I,
        o 15].flatten,
    [o 8, I, o 7, I, o 3, I, o 11, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7, I, o 7,
        I, o 3, I, o 3, I, o 7, I, o 11, I, o 3, I, o 3, I, o 3, a, T, h, h, h, h, h,
        h, c, o 7].flatten,
    [o 8, I, o 7, I, o 3, a, h, h, h, Y, h, h, h, c, o 3, I, o 7, I, o 3, I, o 3,
        I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 11, I, o 3, I, o 3, I,
        o 11, I, o 7].flatten,
    [o 8, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 3, I, o 3, I, o 7, I, o 11, I, o 3, I, o 3, a, h, h, h, Y, h, h,
        h, c, o 3, I, o 7].flatten,
    [o 8, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, d, T, h, h, c, o 3, I, o 3, I, o 7, I,
        o 3, I, o 3, I, o 7].flatten,
    [o 8, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 2, d, b, o 3, a, c, o 5, d, b, o 3, a, c, o 2, I, o 3, I, o 3, I,
        o 7, I, o 3, I, o 3, I, o 7].flatten,
    [o 8, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7,
        I, o 7, I, D, pair, up, F, plain, F, plain, F, up, F, plain, F, plain, F, up,
        F, plain, F, plain, F, up, F, C, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I,
        o 7].flatten,
    [o 8, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7,
        I, o 7, I, A, F, dn, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, pair, B, I, o 3, I, o 3, I, o 7, I, o 3,
        I, o 3, I, o 7].flatten,
    [o 8, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 2, a, c, o 19, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 7].flatten,
    [T, h, h, h, c, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I,
        o 3, I, o 7, I, o 7, I, o 3, I, o 19, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3,
        I, o 3, d, h, h, h].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3,
        I, o 7, I, o 7, I, o 3, I, o 19, a, c, o 1, d, b, o 3, a, c, o 6, a, c, o 2,
        I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3,
        I, o 7, I, o 7, I, o 3, I, o 4, D, pair, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, up, F, up, F, plain, F, plain, F, up, F,
        plain, F, plain, F, plain, F, up, F, C, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3,
        I, o 7, I, o 7, I, o 3, I, o 4, A, F, plain, F, dn, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, pair, B, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7, I, o 3, I, o 3, I, o 3,
        I, o 7, I, o 7, I, o 3, I, o 7, d, b, o 30, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 2, d, b, o 3, a, c, o 5, d, b, o 3, I, o 3,
        I, o 3, I, o 7, I, o 7, I, o 3, I, o 7, I, o 31, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, D, pair, up, F, plain, F, plain, F, up, F,
        plain, F, plain, F, up, F, plain, F, C, I, o 3, I, o 3, I, o 7, I, o 7, I,
        o 3, I, o 7, I, o 31, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, A, F, dn, F, plain, F, dn, F, plain, F, plain,
        F, plain, F, plain, F, plain, pair, B, I, o 3, I, o 3, I, o 7, I, o 7, I, o 3,
        I, o 7, I, o 31, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 2, a, c, o 2, a, c, o 11, I, o 3, I, o 3, I,
        o 7, I, o 7, I, o 3, I, o 7, I, o 31, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 11, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 3, a, T, h, h, c, o 3, I, o 31, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, a, T, h, h, c, o 7, I, o 3, I,
        o 3, I, o 7, I, o 7, I, o 7, I, o 3, I, o 31, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 3, I, o 7, I, o 7, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 7, I, o 3, a, T, h, h, c, o 27, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 3, a, T, h, h, c, o 3, I, o 7, I, o 3, I,
        o 3, I, o 7, I, o 7, I, o 7, I, o 7, I, o 27, I, o 3, I, o 3, I, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 7, I, o 3, I, o 7, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 7, I, o 7, a, c, o 25, d, b, o 3, a, c, o 1, d, b, o 3].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 7, I, o 3, I, o 7, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 7, I, D, pair, plain, F, plain, F, plain, F, up, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, up, F, plain, F, plain, F, up, F, up, F,
        plain, F, C].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 7, I, o 3, I, o 7, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 7, I, A, F, dn, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, pair, B].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 7, I, o 3, I, o 7, I, o 3, I, o 3, I, o 7,
        I, o 7, I, o 7, I, o 2, a, c, o 43].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 7, I, o 3, a, c, o 5, d, b, o 3, a, c, o 1,
        d, b, o 7, a, c, o 5, d, b, o 7, a, c, o 2, I, o 43].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 7, I, D, pair, plain, F, up, F, plain, F,
        plain, F, up, F, plain, F, plain, F, up, F, up, F, plain, F, plain, F, plain,
        F, plain, F, up, F, plain, F, plain, F, up, F, plain, F, plain, F, plain, F,
        plain, F, up, F, C, I, o 43].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 7, I, A, F, plain, F, dn, F, plain, F,
        plain, F, dn, F, plain, F, plain, F, plain, F, plain, F, dn, F, dn, F, plain,
        F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, pair, B, I, o 43].flatten,
    [o 4, I, o 3, I, o 7, I, o 7, I, o 7, I, o 3, d, b, o 5, a, c, o 7, d, b, o 1,
        a, c, o 23, I, o 43].flatten,
    [o 4, a, c, o 1, d, b, o 7, a, c, o 5, d, b, o 7, a, c, o 2, I, o 7, I, o 7, I,
        o 3, I, o 23, I, o 43].flatten,
    [o 1, D, pair, plain, F, up, F, up, F, plain, F, plain, F, plain, F, plain, F,
        up, F, plain, F, plain, F, up, F, plain, F, plain, F, plain, F, plain, F, up,
        F, C, I, o 7, I, o 7, I, o 3, I, o 23, I, o 43].flatten,
    [o 1, A, F, plain, F, dn, F, dn, F, plain, F, plain, F, plain, F, plain, F, dn,
        F, dn, F, plain, F, plain, F, dn, F, plain, F, plain, F, plain, F, plain,
        pair, B, I, o 7, I, o 7, I, o 3, I, o 23, I, o 43].flatten,
    [o 4, d, b, o 1, a, c, o 7, d, b, o 1, a, c, o 3, d, b, o 10, I, o 7, I, o 7,
        I, o 3, I, o 23, I, o 43].flatten,
    [T, h, h, h, b, o 3, I, o 7, I, o 3, I, o 3, I, o 11, I, o 7, I, o 7, I, o 3,
        I, o 23, a, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h,
        h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h].flatten,
    [o 8, I, o 7, I, o 3, I, o 3, a, h, h, h, h, h, h, h, h, h, h, h, U, h, h, h,
        c, o 3, I, o 7, I, o 3, I, o 67].flatten,
    [o 8, I, o 7, I, o 3, I, o 19, I, o 3, a, T, h, h, c, o 3, I, o 3, I, o 67].flatten,
    [o 8, I, o 7, I, o 3, a, T, h, h, h, h, h, h, c, o 11, I, o 7, I, o 3, I, o 3,
        I, o 67].flatten,
    [o 8, I, o 7, I, o 11, I, o 11, I, o 7, I, o 3, I, o 3, a, T, h, h, h, h, h, h,
        c, o 59].flatten,
    [o 8, a, T, h, h, c, o 3, I, o 11, I, o 11, I, o 7, I, o 3, I, o 11, I, o 59].flatten,
    [o 12, I, o 3, I, o 11, I, o 11, I, o 7, I, o 3, a, h, h, h, Y, h, h, h, c,
        o 3, I, o 59].flatten,
    [o 12, I, o 3, a, h, h, h, Y, h, h, h, c, o 3, I, o 11, I, o 7, I, o 7, I, o 3,
        I, o 3, I, o 59].flatten,
    [o 12, I, o 7, I, o 2, d, b, o 3, a, c, o 9, d, b, o 7, a, c, o 5, d, b, o 3,
        I, o 3, I, o 59].flatten,
    [o 12, I, o 7, I, D, pair, up, F, plain, F, plain, F, up, F, plain, F, plain,
        F, plain, F, plain, F, up, F, plain, F, plain, F, plain, F, plain, F, up, F,
        plain, F, plain, F, up, F, plain, F, C, I, o 3, I, o 59].flatten,
    [o 12, I, o 7, I, A, F, dn, F, plain, F, dn, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, pair, B, I, o 3, I, o 59].flatten,
    [o 12, I, o 7, I, o 2, a, c, o 2, a, c, o 31, I, o 3, I, o 59].flatten,
    [o 12, I, o 7, I, o 3, I, o 3, a, T, h, h, c, o 27, I, o 3, I, o 59].flatten,
    [o 12, I, o 7, I, o 3, a, T, h, h, c, o 3, I, o 27, I, o 3, I, o 59].flatten,
    [o 12, I, o 7, I, o 7, I, o 3, a, c, o 25, d, b, o 3, a, c, o 58].flatten,
    [o 12, I, o 7, I, o 7, I, D, pair, plain, F, up, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, up, F, plain, F, plain, F, up, F, C, o 56].flatten,
    [o 12, I, o 7, I, o 7, I, A, F, plain, F, dn, F, plain, F, plain, F, dn, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, F, plain, pair, B, o 56].flatten,
    [o 12, I, o 7, I, o 7, I, o 3, d, b, o 5, a, c, o 83].flatten,
    [o 12, a, c, o 5, d, b, o 7, a, c, o 2, I, o 7, I, o 83].flatten,
    [o 1, D, pair, plain, F, plain, F, plain, F, plain, F, plain, F, up, F, plain,
        F, plain, F, up, F, plain, F, plain, F, plain, F, plain, F, up, F, C, I, o 7,
        I, o 83].flatten,
    [o 1, A, F, dn, F, plain, F, plain, F, dn, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, pair, B, I,
        o 7, I, o 83].flatten,
    [o 3, a, c, o 3, d, b, o 22, I, o 7, I, o 83].flatten,
    [o 4, I, o 3, a, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h, h,
        h, h, U, h, h, h, c, o 3, I, o 83].flatten,
    [o 4, I, o 31, I, o 3, a, T, h, h, c, o 79].flatten,
    [o 4, a, T, h, h, c, o 27, I, o 7, I, o 79].flatten,
    [o 8, a, c, o 25, d, b, o 7, a, c, o 78].flatten,
    [o 1, D, pair, plain, F, plain, F, plain, F, up, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, up, F, plain, F, plain, F, plain, F, plain, F, up, F, C,
        o 76].flatten,
    [o 1, A, F, plain, F, dn, F, dn, F, plain, F, plain, F, plain, F, plain, F,
        plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain,
        F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, F, plain, pair, B,
        o 76].flatten,
    [o 4, d, b, o 1, a, c, o 115].flatten ]

/-- Read a square, treating all positions outside the table as blank. -/
def interior (live neg : Bool) : Pattern := fun i j =>
  ((rows live neg).getD i []).getD j (blank, east)

/-- Side of the unrotated piece corresponding to a given exposed side. -/
def back : Spin → Spin → Spin
  | east, s => s
  | north, east => south
  | north, north => east
  | north, west => north
  | north, south => west
  | west, east => west
  | west, north => south
  | west, west => east
  | west, south => north
  | south, east => north
  | south, north => west
  | south, west => south
  | south, south => east

/-- Bundle count on a particular side of a rotated glyph. -/
def sockets (g : Glyph) (side : Spin) := count g.1 (back g.2 side)

/-- A horizontal pass comparing east and west bundle counts. -/
def across (start stop : ℕ) : List Glyph → Bool
  | [] => start == stop
  | a :: l =>
    sockets a west == start && across (sockets a east) stop l

/-- Check the north and south bundle counts against a neighboring row. -/
def vertical : List Glyph → List Glyph → Bool
  | [], [] => true
  | a :: l, b :: k => sockets a south == sockets b north && vertical l k
  | _, _ => false

/-- Two vertical bundles at columns 4 and 8. -/
def rim : List Glyph :=
  List.replicate 4 (blank, east) ++ [(bar, north)] ++
    List.replicate 3 (blank, east) ++ [(bar, north)] ++ List.replicate 115 (blank, east)

/-- Starting from the preceding row and the given row number, test
successive rows for matching vertical and horizontal counts. Require
one bundle on either side in rows 60 and 85, none in other rows,
and the stated rim at the bottom. -/
def joins : ℕ → List Glyph → List (List Glyph) → Bool
  | _, l, [] => vertical l rim
  | i, l, r :: rs =>
    let n := if i = 60 ∨ i = 85 then 1 else 0
    vertical l r && across n n r && joins (i + 1) r rs

/-- The adjoining bundles and the four exposed boundaries of the array. -/
def matched (rs : List (List Glyph)) :=
  rs.length == 114 && joins 0 rim rs

private theorem absent : matched (rows false false) = true := by decide +kernel

private theorem positive : matched (rows true false) = true := by decide +kernel

private theorem negative : matched (rows true true) = true := by decide +kernel

private theorem extra : matched (rows false true) = true := by decide +kernel

/-- Every mask choice gives 114 rows with matching bundle counts at
internal seams and the prescribed bundles on the four outer sides. -/
theorem matched_rows (live neg : Bool) : matched (rows live neg) = true := by
  cases live <;> cases neg
  · exact absent
  · exact extra
  · exact positive
  · exact negative

/-- Transverse coordinates of the terminals of zero, one, or two bundles. -/
def tracks : ℕ → List ℤ
  | 0 => []
  | 1 => [-2500, -1500, -500, 500, 1500, 2500]
  | _ => [-7500, -6500, -5500, -4500, -3500, -2500, 2500, 3500, 4500, 5500, 6500, 7500]

/-- Read a boundary point using increasing horizontal or vertical coordinate. -/
def exitAt : Spin → ℤ → Z
  | east, t => (10000, t)
  | west, t => (-10000, t)
  | north, t => (t, 10000)
  | south, t => (t, -10000)

/-- Test all terminal locations in both directions against the stated
number of bundles. -/
def profile (g : Glyph) (s : Spin) : Bool :=
  let xs := tracks (sockets g s)
  let ys := ends (tile g)
  (xs.all fun x => ys.contains (exitAt s x)) &&
    ys.all fun y =>
      let x := match s with
        | east | west => y.2
        | north | south => y.1
      y != exitAt s x || xs.contains x

private theorem profiles (g : Glyph) (s : Spin) : profile g s = true := by
  obtain ⟨k, r⟩ := g
  cases k <;> cases r <;> cases s <;> decide +kernel

/-- The number of bundles determines all exposed terminals on that side. -/
theorem terminal_iff (g : Glyph) (s : Spin) (x : ℤ) :
    exitAt s x ∈ ends (tile g) ↔ x ∈ tracks (sockets g s) := by
  obtain ⟨a, b⟩ := Bool.and_eq_true _ _ |>.mp (profiles g s)
  constructor
  · intro h
    have := List.all_eq_true.mp b _ h
    cases s <;> simpa [exitAt] using this
  · intro h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp a _ h)

private theorem hor {r : List Glyph} {a b : ℕ} (h : across a b r = true)
    (j : ℕ) (hj : j + 1 < r.length) : sockets r[j] east = sockets r[j+1] west := by
  induction r generalizing a j with
  | nil => simp at hj
  | cons g r ih =>
    have hr := (Bool.and_eq_true _ _ |>.mp h).2
    cases j with
    | zero =>
      cases r with
      | nil => simp at hj
      | cons k l => exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hr).1).symm
    | succ j => exact ih hr j (by simpa using hj)

private theorem vert {l k : List Glyph} (h : vertical l k = true) :
    l.length = k.length ∧ ∀ j, ∀ hj : j < l.length, ∀ hk : j < k.length,
      sockets l[j] south = sockets k[j] north := by
  induction l generalizing k with
  | nil => cases k <;> simp_all [vertical]
  | cons g l ih =>
    cases k with
    | nil => simp [vertical] at h
    | cons f k =>
      obtain ⟨hs, hh⟩ := Bool.and_eq_true _ _ |>.mp h
      have hl := ih hh
      refine ⟨congrArg Nat.succ hl.1, ?_⟩
      rintro (_ | j) hj hk
      · exact beq_iff_eq.mp hs
      · exact hl.2 _ (by simpa using hj) (by simpa using hk)

private theorem at_row {n : ℕ} {l : List Glyph} {rs : List (List Glyph)}
    (h : joins n l rs = true) (hl : l.length = 124) (i : ℕ) (hi : i < rs.length) :
    rs[i].length = 124 ∧ (∃ u, across u u rs[i] = true) ∧
      vertical rs[i] (rs.getD (i + 1) rim) = true := by
  induction rs generalizing n l i with
  | nil => simp at hi
  | cons r rs ih =>
    rw [joins] at h
    simp only [Bool.and_eq_true] at h
    have hr := (vert h.1.1).1.symm.trans hl
    cases i with
    | succ i =>
      simpa [List.getD_eq_getElem?_getD] using ih h.2 hr i (by simpa using hi)
    | zero =>
      refine ⟨hr, ⟨_, h.1.2⟩, ?_⟩
      cases rs with
      | nil => exact h.2
      | cons f rs => exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h.2).1).1

private theorem description (live neg : Bool) :
    (rows live neg).length = 114 ∧ joins 0 rim (rows live neg) = true := by
  simpa [matched] using matched_rows live neg

private theorem row_east (live neg : Bool) (i j : ℕ) (hi : i < 114) (hj : j + 1 < 124) :
    sockets (interior live neg i j) east = sockets (interior live neg i (j+1)) west := by
  obtain ⟨hn, h⟩ := description live neg
  have hi' : i < (rows live neg).length := by omega
  obtain ⟨hl, ⟨_, hrow⟩, _⟩ := at_row h (by simp [rim]) _ hi'
  have hj' : j + 1 < (rows live neg)[i].length := hl.symm ▸ hj
  simpa [interior, List.getD_eq_getElem?_getD, hi', hj', Nat.lt_of_succ_lt hj']
    using hor hrow j hj'

private theorem row_south (live neg : Bool) (i j : ℕ) (hi : i + 1 < 114) (hj : j < 124) :
    sockets (interior live neg i j) south = sockets (interior live neg (i+1) j) north := by
  obtain ⟨hn, h⟩ := description live neg
  have hi' : i < (rows live neg).length := by omega
  have hs : i + 1 < (rows live neg).length := by omega
  obtain ⟨hl, _, hrow⟩ := at_row h (by simp [rim]) _ hi'
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some] at hrow
  obtain ⟨he, hv⟩ := vert hrow
  have hj₁ : j < (rows live neg)[i].length := hl.symm ▸ hj
  have hj₂ : j < (rows live neg)[i + 1].length := he ▸ hj₁
  simpa [interior, List.getD_eq_getElem?_getD, hi', hs, hj₁, hj₂] using hv j hj₁ hj₂

/-- Absolute positions of the terminals on one side of a translated square. -/
def terminals (p : Pattern) (v : Z) (i j : ℕ) (s : Spin) : Set Z :=
  {q | ∃ t, exitAt s t ∈ ends (tile (p i j)) ∧ q = base v i j + exitAt s t}

/-- A certificate of local geometry, terminal matching between squares,
the external interface, and separation of arcs with distinct endpoints. -/
structure Certified (live neg : Bool) (v : Z) : Prop where
  localGeometry : ∀ i j, check (interior live neg i j) = true
  boundary : matched (rows live neg) = true
  horizontal : ∀ i < 114, ∀ j, j + 1 < 124 →
    terminals (interior live neg) v i j east = terminals (interior live neg) v i (j + 1) west
  downward : ∀ i, i + 1 < 114 → ∀ j < 124,
    terminals (interior live neg) v i j south = terminals (interior live neg) v (i + 1) j north
  disjoint : ∀ a b, Drawn (interior live neg) v a → Drawn (interior live neg) v b →
    Separate a b → Disjoint (trace a) (trace b)

/-- At any integer translation, for either value of each of the two mask
bits, all pieces of the interior template pass the geometric tests, the
table passes its boundary check, the exposed wire ends agree at all
internal seams, and arcs without a common endpoint have disjoint closed
segments. -/
theorem certified (live neg : Bool) (v : Z) : Certified live neg v where
  localGeometry _ _ := checked _
  boundary := matched_rows live neg
  horizontal i hi j hj := by
    ext q
    refine exists_congr fun t => ?_
    have h : base v i j + exitAt east t = base v i (j + 1) + exitAt west t := by
      simp [base, exitAt, Prod.ext_iff]
      omega
    rw [terminal_iff, terminal_iff, row_east live neg i j hi hj, h]
  downward i hi j hj := by
    ext q
    refine exists_congr fun t => ?_
    have h : base v i j + exitAt south t = base v (i + 1) j + exitAt north t := by
      simp [base, exitAt, Prod.ext_iff]
      omega
    rw [terminal_iff, terminal_iff, row_south live neg i j hi hj, h]
  disjoint _ _ ha hb := apart ha hb

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Tiles
