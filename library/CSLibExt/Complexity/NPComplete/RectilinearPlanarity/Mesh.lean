/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Drawing
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Prod

/-!
# Compass offsets on a rectangular mesh

A signed bend sum is assigned to each eastward or northward link.
Vanishing circulation around every unit square yields a compass
offset at each vertex. A zero boundary assignment keeps the whole
frame at offset zero.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing
open Finset

/-- A link starts at a pair of coordinates. False means east, true north. -/
abbrev Link := (ℕ × ℕ) × Bool

/-- Eastward link from `(x,y)`. -/
def east (x y : ℕ) : Link := ((x, y), false)

/-- Northward link from `(x,y)`. -/
def north (x y : ℕ) : Link := ((x, y), true)

/-- Final coordinates of a link in the index mesh. -/
def tip (e : Link) : ℕ × ℕ :=
  if e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)

/-- Numbers of columns and rows of bounded faces, both positive. -/
structure Mesh where
  /-- Number of columns. -/
  w : ℕ
  /-- Number of rows. -/
  h : ℕ
  /-- There is at least one column. -/
  wide : 0 < w
  /-- There is at least one row. -/
  high : 0 < h

/-- Circulation of a link assignment around one index square. -/
def curl (q : Link → ℤ) (x y : ℕ) : ℤ :=
  q (east x y) + q (north (x + 1) y) - q (east x (y + 1)) - q (north x y)

namespace Mesh

/-- All index vertices, including the frame. -/
def points (m : Mesh) := range (m.w + 1) ×ˢ range (m.h + 1)

/-- All positive links, including the frame. -/
def links (m : Mesh) : Finset Link :=
  ((range m.w ×ˢ range (m.h + 1)).image fun a => (a, false)) ∪
  ((range (m.w + 1) ×ˢ range m.h).image fun a => (a, true))

variable {m : Mesh} {x y : ℕ} {q : Link → ℤ}

/-- Coordinate test for an eastward link. -/
theorem mem_east : east x y ∈ m.links ↔ x < m.w ∧ y ≤ m.h := by
  simp [links, east]

/-- Coordinate test for a northward link. -/
theorem mem_north : north x y ∈ m.links ↔ x ≤ m.w ∧ y < m.h := by
  simp [links, north]

/-- Split a sum over links into the two coordinate directions. -/
theorem sum_links {A : Type*} [AddCommMonoid A] (m : Mesh) (f : Link → A) :
    ∑ e ∈ m.links, f e =
      (∑ x ∈ range m.w, ∑ y ∈ range (m.h + 1), f (east x y)) +
      ∑ x ∈ range (m.w + 1), ∑ y ∈ range m.h, f (north x y) := by
  rw [links, sum_union, sum_image, sum_image, sum_product, sum_product]
  · rfl
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · simp [Finset.disjoint_left]

/-- Signed sums of at most two bends per link, vanishing on the
frame and with zero circulation around each bounded face. -/
structure Balanced (m : Mesh) (q : Link → ℤ) : Prop where
  /-- Local bend bound. -/
  small : ∀ e ∈ m.links, |q e| ≤ 2
  /-- Horizontal boundary values. -/
  horizontal : ∀ x < m.w, q (east x 0) = 0 ∧ q (east x m.h) = 0
  /-- Vertical boundary values. -/
  vertical : ∀ y < m.h, q (north 0 y) = 0 ∧ q (north m.w y) = 0
  /-- An integer condition before taking headings modulo four. -/
  balance : ∀ x < m.w, ∀ y < m.h, curl q x y = 0

/-- Sum vertically from the bottom, in quarter turns. -/
def offset (q : Link → ℤ) (v : ℕ × ℕ) : Fin 4 :=
  ((∑ y ∈ range v.2, q (north v.1 y) : ℤ) : Fin 4)

/-- Offsets differ by the assigned bend sum on each vertical link. -/
theorem offset_up (q : Link → ℤ) (x y : ℕ) :
    offset q (x, y + 1) = offset q (x, y) + (q (north x y) : Fin 4) := by
  simp [offset, sum_range_succ]

/-- In a balanced assignment the offset increases by the assigned quarter turns modulo
four on every eastward mesh link. -/
theorem Balanced.right (b : m.Balanced q) (hx : x < m.w) (hy : y ≤ m.h) :
    offset q (x + 1, y) = offset q (x, y) + (q (east x y) : Fin 4) := by
  induction y with
  | zero => simp [offset, (b.horizontal _ hx).1]
  | succ y ih =>
    have he := b.balance x hx y hy
    unfold curl at he
    rw [offset_up, offset_up, ih (by omega), add_assoc, add_assoc,
      ← Int.cast_add, ← Int.cast_add, show q (east x y) + q (north (x + 1) y) =
        q (north x y) + q (east x (y + 1)) by omega]

/-- A balanced assignment has zero compass offset on all four frame sides. -/
theorem Balanced.frame (b : m.Balanced q) :
    (∀ x ≤ m.w, offset q (x, 0) = 0 ∧ offset q (x, m.h) = 0) ∧
    (∀ y ≤ m.h, offset q (0, y) = 0 ∧ offset q (m.w, y) = 0) := by
  have hv (y) (hy : y ≤ m.h) : offset q (0, y) = 0 ∧ offset q (m.w, y) = 0 := by
    induction y with
    | zero => simp [offset]
    | succ y ih =>
      obtain ⟨hl, hr⟩ := ih (by omega)
      rw [offset_up, offset_up, hl, hr, (b.vertical _ hy).1, (b.vertical _ hy).2]
      simp
  refine ⟨fun x hx => ⟨by simp [offset], ?_⟩, hv⟩
  induction x with
  | zero => exact (hv _ le_rfl).1
  | succ x ih =>
    rw [b.right hx le_rfl, ih (by omega), (b.horizontal x hx).2]
    simp

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
