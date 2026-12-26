/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.PackedMemoryArray
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Packed memory arrays on concrete instances

Most examples use arrays of natural numbers with `2 ^ 2 = 4` segments of `2` slots and the density
thresholds `ρ_leaf = 1/8`, `ρ_root = 1/4`, `τ_root = 1/2`, so that at depths `0`, `1`, `2` the
upper thresholds are `1/2`, `3/4`, `1` and the lower ones `1/4`, `3/16`, `1/8`. -/

namespace Cslib.Algorithms.Lean.PackedMemoryArray.Tests

open PackedMemoryArray

/-! ### Checking segments and spreads by evaluation -/

/-- `IsSegmentOf` with its quantifier over held elements bounded by the slot, which `decide`
evaluates. -/
private theorem isSegmentOf_iff {α : Type*} [LinearOrder α] {s h : ℕ}
    {A : PackedMemoryArray α s h} {x : α} {j : ℕ} :
    A.IsSegmentOf x j ↔ j < 2 ^ h ∧ ∀ p : Fin (s * 2 ^ h), ∀ a ∈ A.slot p,
      ((p : ℕ) < j * s → a ≤ x) ∧ ((j + 1) * s ≤ (p : ℕ) → x ≤ a) :=
  Iff.rfl

/-- Even spreading over a window of positive capacity `w`, from the defining inequality multiplied
by `w`, which `decide` evaluates. -/
private theorem evenlySpread_of_int {α : Type*} [LinearOrder α] {s h : ℕ}
    {A : PackedMemoryArray α s h} {d i k : ℕ} (hw : 0 < capacity s h d)
    (H : ∀ b, b ≤ capacity s h d → ∀ a, a ≤ b →
      |((A.occupancy (Finset.Ico (i * capacity s h d + a) (i * capacity s h d + b)) : ℤ) *
          capacity s h d - ((b : ℤ) - a) * k)| < capacity s h d) :
    A.EvenlySpread d i k := by
  intro a b hab hb
  have key := H b hb a hab
  generalize A.occupancy (Finset.Ico (i * capacity s h d + a) (i * capacity s h d + b)) = O
    at key ⊢
  generalize capacity s h d = W at hw key ⊢
  have hW : (0 : ℝ) < W := by exact_mod_cast hw
  have hW0 : (W : ℝ) ≠ 0 := hW.ne'
  have key' : |(O : ℝ) * W - ((b : ℝ) - a) * k| < W := by exact_mod_cast key
  rw [show (O : ℝ) - ((b : ℝ) - a) * k / W = ((O : ℝ) * W - ((b : ℝ) - a) * k) / W by
    field_simp, abs_div, abs_of_pos hW, div_lt_one hW]
  exact key'

/-! ### Thresholds and the implicit tree -/

/-- The thresholds `ρ_leaf = 1/8`, `ρ_root = 1/4`, `τ_root = 1/2`. -/
private noncomputable def T : Thresholds where
  lowerLeaf := 1 / 8
  lowerRoot := 1 / 4
  upperRoot := 1 / 2
  lowerLeaf_pos := by norm_num
  lowerLeaf_lt_lowerRoot := by norm_num
  lowerRoot_lt_upperRoot := by norm_num
  upperRoot_lt_one := by norm_num

-- The upper threshold decreases linearly from the leaves to the root, the lower one increases.
example : T.upper 2 0 = 1 / 2 ∧ T.upper 2 1 = 3 / 4 ∧ T.upper 2 2 = 1 := by
  norm_num [Thresholds.upper, AffineMap.lineMap_apply_ring', T]

example : T.lower 2 0 = 1 / 4 ∧ T.lower 2 1 = 3 / 16 ∧ T.lower 2 2 = 1 / 8 := by
  norm_num [Thresholds.lower, AffineMap.lineMap_apply_ring', T]

-- With a single segment, which is both root and leaf, the root thresholds apply.
example : T.upper 0 0 = 1 / 2 ∧ T.lower 0 0 = 1 / 4 := by
  norm_num [Thresholds.upper, Thresholds.lower, AffineMap.lineMap_apply_ring', T]

-- For any thresholds, with `h > 0` and `s > 0`, a segment holding `c` elements does not exceed its
-- upper threshold `1` once it holds a new element exactly when `c < s`: it has a free slot.
example (T' : Thresholds) {s h c : ℕ} (hs : 0 < s) (hh : 0 < h) :
    density s h h (c + 1) ≤ T'.upper h h ↔ c < s := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Thresholds.upper, div_self hh', AffineMap.lineMap_apply_one, density, capacity,
    Nat.sub_self, pow_zero, mul_one, div_le_one hs', Nat.cast_le]
  omega

-- Nodes of depth `0`, `1`, `2` have `8`, `4`, `2` slots.
example : capacity 2 2 0 = 8 ∧ capacity 2 2 1 = 4 ∧ capacity 2 2 2 = 2 := by decide

-- The root's window is the whole array, node `(1, 1)` has slots `4` to `7`, and segment `3`, the
-- leaf `(2, 3)`, has slots `6` and `7`.
example : window 2 2 0 0 = Finset.range 8 ∧ window 2 2 1 1 = Finset.Ico 4 8 ∧
    window 2 2 2 3 = Finset.Ico 6 8 := by decide

-- The ancestors of segment `3` are itself, node `(1, 1)` and the root.
example : ancestor 2 2 3 = 3 ∧ ancestor 2 1 3 = 1 ∧ ancestor 2 0 3 = 0 := by decide

/-! ### Even spreads -/

/-- Four elements in alternate slots. -/
private def E' : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, none, some 15, none, some 20, none, some 30, none], by decide⟩

/-- The elements of `E'`, shifted by one slot. -/
private def shifted : PackedMemoryArray ℕ 2 2 :=
  ⟨![none, some 10, none, some 15, none, some 20, none, some 30], by decide⟩

/-- The elements of `E'`, packed at the left of the segments `0` and `2`. -/
private def paired : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, some 15, none, none, some 20, some 30, none, none], by decide⟩

/-- The elements of `E'`, packed at the left of the array. -/
private def packed : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, some 15, some 20, some 30, none, none, none, none], by decide⟩

-- Both alternating layouts spread four elements evenly over the whole array.
example : E'.EvenlySpread 0 0 4 := evenlySpread_of_int (by decide) (by decide)

example : shifted.EvenlySpread 0 0 4 := evenlySpread_of_int (by decide) (by decide)

-- Pairs of elements are not even: the two slots `0` and `1` hold `2` elements, not `1`.
example : ¬ paired.EvenlySpread 0 0 4 := by
  intro h
  have h02 := h 0 2 (by norm_num) (by decide)
  rw [show paired.occupancy (Finset.Ico (0 * capacity 2 2 0 + 0) (0 * capacity 2 2 0 + 2)) = 2
    by decide] at h02
  norm_num [capacity] at h02

-- Nor is a packed layout: the first four slots hold `4` elements, not `2`.
example : ¬ packed.EvenlySpread 0 0 4 := by
  intro h
  have h04 := h 0 4 (by norm_num) (by decide)
  rw [show packed.occupancy (Finset.Ico (0 * capacity 2 2 0 + 0) (0 * capacity 2 2 0 + 4)) = 4
    by decide] at h04
  norm_num [capacity, abs_lt] at h04

/-- Four elements in the slots `0`, `3`, `6` and `8` of ten: the gaps between them are `2`, `2`
and `1`. -/
private def gapped : PackedMemoryArray ℕ 5 1 :=
  ⟨![some 1, none, none, some 2, none, none, some 3, none, some 4, none], by decide⟩

/-- Four elements in the slots `0`, `3`, `5` and `8` of ten, the slots `⌈10 t / 4⌉`. -/
private def ceiled : PackedMemoryArray ℕ 5 1 :=
  ⟨![some 1, none, none, some 2, none, some 3, none, none, some 4, none], by decide⟩

-- Gaps that differ by at most one do not make a spread even: the slots `1` to `5` of `gapped`
-- hold `1` element against a share of `2`.
example : ¬ gapped.EvenlySpread 0 0 4 := by
  intro h
  have h16 := h 1 6 (by norm_num) (by decide)
  rw [show gapped.occupancy (Finset.Ico (0 * capacity 5 1 0 + 1) (0 * capacity 5 1 0 + 6)) = 1
    by decide] at h16
  norm_num [capacity] at h16

example : ceiled.EvenlySpread 0 0 4 := evenlySpread_of_int (by decide) (by decide)

/-! ### Insertions -/

/-- Segment `0` holds `10, 20`; the other slots are gaps. -/
private def B : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, some 20, none, none, none, none, none, none], by decide⟩

/-- `B` after inserting `15`: the parent window of segment `0` holds `10, 15, 20`. -/
private def B' : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, some 15, some 20, none, none, none, none, none], by decide⟩

example : B.elements = [10, 20] ∧ B'.elements = [10, 15, 20] := by decide

-- Segment `0` is the only segment of `15` in `B`.
example : B.IsSegmentOf 15 0 ∧ ¬ B.IsSegmentOf 15 1 := by
  simp only [isSegmentOf_iff]
  decide

-- Holding `15`, the full segment `0` exceeds its upper threshold `1`, and its parent window, then
-- holding `3` elements in `4` slots, is within its thresholds `3/16` and `3/4`: the parent window
-- is rebalanced.
example : IsInsertion T B 15 B' := by
  refine ⟨by decide, 0, 1, by simp only [isSegmentOf_iff]; decide, Or.inr ⟨?_, by norm_num, ?_,
    fun e h1 h2 => absurd h2 (by omega)⟩, by decide, evenlySpread_of_int (by decide) (by decide)⟩
  · rw [show B.count 2 0 = 2 by decide]
    norm_num [density, capacity, Thresholds.upper, AffineMap.lineMap_apply_ring', T]
  · rw [show B.count 1 (ancestor 2 1 0) = 2 by decide]
    norm_num [WithinThresholds, density, capacity, Thresholds.upper, Thresholds.lower,
      AffineMap.lineMap_apply_ring', T]

/-- Segment `0` holds `10` and segment `2` holds `30`, each in its first slot. -/
private def C : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, none, none, none, some 30, none, none, none], by decide⟩

/-- `C` after inserting `35` into segment `2`. -/
private def C₂ : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, none, none, none, some 30, some 35, none, none], by decide⟩

/-- `C` after inserting `35` into segment `3`. -/
private def C₃ : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, none, none, none, some 30, none, none, some 35], by decide⟩

-- Segments `2` and `3` are segments of `35` in `C`, and segment `1` is not.
example : C.IsSegmentOf 35 2 ∧ C.IsSegmentOf 35 3 ∧ ¬ C.IsSegmentOf 35 1 := by
  simp only [isSegmentOf_iff]
  decide

-- Either segment may receive `35`. Holding it, neither exceeds its upper threshold `1`, so the
-- receiving segment itself is rebalanced.
example : IsInsertion T C 35 C₂ := by
  refine ⟨by decide, 2, 2, by simp only [isSegmentOf_iff]; decide, Or.inl ⟨rfl, ?_⟩, by decide,
    evenlySpread_of_int (by decide) (by decide)⟩
  rw [show C.count 2 2 = 1 by decide]
  norm_num [density, capacity, Thresholds.upper, AffineMap.lineMap_apply_ring', T]

example : IsInsertion T C 35 C₃ := by
  refine ⟨by decide, 3, 2, by simp only [isSegmentOf_iff]; decide, Or.inl ⟨rfl, ?_⟩, by decide,
    evenlySpread_of_int (by decide) (by decide)⟩
  rw [show C.count 2 3 = 0 by decide]
  norm_num [density, capacity, Thresholds.upper, AffineMap.lineMap_apply_ring', T]

/-- A single segment of `4` slots holding `5` in its first slot. -/
private def G : PackedMemoryArray ℕ 4 0 :=
  ⟨![some 5, none, none, none], by decide⟩

/-- `G` after inserting `7`, its two elements spread evenly over the segment. -/
private def G' : PackedMemoryArray ℕ 4 0 :=
  ⟨![some 5, none, some 7, none], by decide⟩

/-- `G` with `7` placed right after `5`. -/
private def G'' : PackedMemoryArray ℕ 4 0 :=
  ⟨![some 5, some 7, none, none], by decide⟩

-- A single segment is also the root and has the root thresholds: holding `7`, it is at density
-- `1/2 ≤ τ_root`, so it is rebalanced, its two elements spread evenly over it.
example : IsInsertion T G 7 G' := by
  refine ⟨by decide, 0, 0, by simp only [isSegmentOf_iff]; decide, Or.inl ⟨rfl, ?_⟩, by decide,
    evenlySpread_of_int (by decide) (by decide)⟩
  rw [show G.count 0 0 = 1 by decide]
  norm_num [density, capacity, Thresholds.upper, T]

-- Placing `7` right after `5` is no even spread: the first two slots hold both elements.
example : ¬ IsInsertion T G 7 G'' := by
  rintro ⟨-, j, d, hj, hd, -, hspread⟩
  obtain rfl : j = 0 := by simpa using hj.1
  obtain rfl : d = 0 := by rcases hd with ⟨rfl, -⟩ | ⟨-, hd0, -⟩ <;> omega
  have h02 := hspread 0 2 (by norm_num) (by decide)
  rw [show G''.occupancy (Finset.Ico (ancestor 0 0 0 * capacity 4 0 0 + 0)
      (ancestor 0 0 0 * capacity 4 0 0 + 2)) = 2 by decide,
    show G.count 0 (ancestor 0 0 0) = 1 by decide] at h02
  norm_num [capacity] at h02

/-- Segment `0` holds `10, 20` and segment `1` holds `30` in its first slot. -/
private def E : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, some 20, some 30, none, none, none, none, none], by decide⟩

-- Holding `15`, segment `0` exceeds its upper threshold and its parent window, holding `4`
-- elements in `4` slots, exceeds `3/4`; the whole array, holding `4` elements in `8` slots, is
-- within `1/4` and `1/2`. So the whole array is rebalanced, as in `E'`.
example : IsInsertion T E 15 E' := by
  refine ⟨by decide, 0, 0, by simp only [isSegmentOf_iff]; decide, Or.inr ⟨?_, by norm_num, ?_,
    fun e h1 h2 => ?_⟩, by decide, evenlySpread_of_int (by decide) (by decide)⟩
  · rw [show E.count 2 0 = 2 by decide]
    norm_num [density, capacity, Thresholds.upper, AffineMap.lineMap_apply_ring', T]
  · rw [show E.count 0 (ancestor 2 0 0) = 3 by decide]
    norm_num [WithinThresholds, density, capacity, Thresholds.upper, Thresholds.lower,
      AffineMap.lineMap_apply_ring', T]
  · obtain rfl : e = 1 := by omega
    rw [show E.count 1 (ancestor 2 1 0) = 3 by decide]
    norm_num [WithinThresholds, density, capacity, Thresholds.upper, Thresholds.lower,
      AffineMap.lineMap_apply_ring', T]

-- The same elements packed at the left of the array do not result from inserting `15`.
example : ¬ IsInsertion T E 15 packed := by
  rintro ⟨-, j, d, hj, hd, -, hspread⟩
  obtain rfl : j = 0 := by
    by_contra hne
    have := (hj.2 ⟨1, by decide⟩ 20 rfl).1 (by simp; omega)
    omega
  obtain rfl : d = 0 := by
    rcases hd with ⟨rfl, hle⟩ | ⟨-, hd2, hin, -⟩
    · rw [show E.count 2 0 = 2 by decide] at hle
      norm_num [density, capacity, Thresholds.upper, AffineMap.lineMap_apply_ring', T] at hle
    · interval_cases d
      · rfl
      · rw [show E.count 1 (ancestor 2 1 0) = 3 by decide] at hin
        norm_num [WithinThresholds, density, capacity, Thresholds.upper, Thresholds.lower,
          AffineMap.lineMap_apply_ring', T] at hin
  have h04 := hspread 0 4 (by norm_num) (by decide)
  rw [show packed.occupancy (Finset.Ico (ancestor 2 0 0 * capacity 2 2 0 + 0)
      (ancestor 2 0 0 * capacity 2 2 0 + 4)) = 4 by decide,
    show E.count 0 (ancestor 2 0 0) = 3 by decide] at h04
  norm_num [capacity, abs_lt] at h04

/-- Segments `0` and `1` hold `10, 20, 30, 40`; the other slots are gaps. -/
private def D : PackedMemoryArray ℕ 2 2 :=
  ⟨![some 10, some 20, some 30, some 40, none, none, none, none], by decide⟩

-- The segments of `25` are `0` and `1`. Holding `25`, either exceeds its upper threshold, and
-- neither its parent window (`5` elements in `4` slots) nor the whole array (`5` in `8`) is
-- within its thresholds: no array results from inserting `25`.
example (D' : PackedMemoryArray ℕ 2 2) : ¬ IsInsertion T D 25 D' := by
  rintro ⟨-, j, d, hj, hd, -, -⟩
  have hj1 : j ≤ 1 := by
    by_contra hne
    have := (hj.2 ⟨2, by decide⟩ 30 rfl).1 (by simp; omega)
    omega
  rcases hd with ⟨-, hle⟩ | ⟨-, hd2, hin, -⟩
  · rw [show D.count 2 j = 2 by interval_cases j <;> decide] at hle
    norm_num [density, capacity, Thresholds.upper, AffineMap.lineMap_apply_ring', T] at hle
  · rw [show D.count d (ancestor 2 d j) = 4 by interval_cases j <;> interval_cases d <;> decide]
      at hin
    interval_cases d <;>
      norm_num [WithinThresholds, density, capacity, Thresholds.upper, Thresholds.lower,
        AffineMap.lineMap_apply_ring', T] at hin

/-- The thresholds `ρ_leaf = 1/2`, `ρ_root = 3/5`, `τ_root = 7/10`, so that at depths `0`, `1`,
`2` the upper thresholds are `7/10`, `17/20`, `1` and the lower ones `3/5`, `11/20`, `1/2`. -/
private noncomputable def T₂ : Thresholds where
  lowerLeaf := 1 / 2
  lowerRoot := 3 / 5
  upperRoot := 7 / 10
  lowerLeaf_pos := by norm_num
  lowerLeaf_lt_lowerRoot := by norm_num
  lowerRoot_lt_upperRoot := by norm_num
  upperRoot_lt_one := by norm_num

-- An ancestor can be passed over for being below its lower threshold. Under `T₂`, inserting `15`
-- into `E` has no result: holding `15`, segment `0` exceeds its upper threshold `1`, its parent
-- window (`4` elements in `4` slots) exceeds `17/20`, and the whole array (`4` in `8`) is below
-- its lower threshold `3/5`. Under `T`, the whole array is rebalanced instead.
example (A' : PackedMemoryArray ℕ 2 2) : ¬ IsInsertion T₂ E 15 A' := by
  rintro ⟨-, j, d, hj, hd, -, -⟩
  obtain rfl : j = 0 := by
    by_contra hne
    have := (hj.2 ⟨1, by decide⟩ 20 rfl).1 (by simp; omega)
    omega
  rcases hd with ⟨-, hle⟩ | ⟨-, hd2, hin, -⟩
  · rw [show E.count 2 0 = 2 by decide] at hle
    norm_num [density, capacity, Thresholds.upper, AffineMap.lineMap_apply_ring', T₂] at hle
  · interval_cases d
    · rw [show E.count 0 (ancestor 2 0 0) = 3 by decide] at hin
      norm_num [WithinThresholds, density, capacity, Thresholds.upper, Thresholds.lower,
        AffineMap.lineMap_apply_ring', T₂] at hin
    · rw [show E.count 1 (ancestor 2 1 0) = 3 by decide] at hin
      norm_num [WithinThresholds, density, capacity, Thresholds.upper, Thresholds.lower,
        AffineMap.lineMap_apply_ring', T₂] at hin

/-! ### The order of the second source's steps -/

/-- The thresholds `ρ_leaf = 1/8`, `ρ_root = 1/4`, `τ_root = 3/4`. -/
private noncomputable def T₃ : Thresholds where
  lowerLeaf := 1 / 8
  lowerRoot := 1 / 4
  upperRoot := 3 / 4
  lowerLeaf_pos := by norm_num
  lowerLeaf_lt_lowerRoot := by norm_num
  lowerRoot_lt_upperRoot := by norm_num
  upperRoot_lt_one := by norm_num

/-- Segment `0` of two segments of `4` slots holds `10, 20, 30, 40`. -/
private def F : PackedMemoryArray ℕ 4 1 :=
  ⟨![some 10, some 20, some 30, some 40, none, none, none, none], by decide⟩

/-- What the second source's steps give from `F` and `25` under `T₃`, spreading `k` elements over
`w` slots at the slots `⌊w t / k⌋`. Segment `0` is full, so the source tests the root before
placing `25`; the root is within its thresholds, its `4` elements go to the slots `0`, `2`, `4`,
`6`, and then `10, 20, 25` are spread over segment `0`. -/
private def F' : PackedMemoryArray ℕ 4 1 :=
  ⟨![some 10, some 20, some 25, none, some 30, none, some 40, none], by decide⟩

-- Before `25` is placed, the root of `F` holds `4` elements in `8` slots, within its thresholds
-- `1/4` and `3/4`; and segment `0` of `F'` holds `10, 20, 25` evenly.
example : WithinThresholds T₃ 4 1 0 (F.count 0 0) ∧ F'.EvenlySpread 1 0 3 := by
  refine ⟨?_, evenlySpread_of_int (by decide) (by decide)⟩
  rw [show F.count 0 0 = 4 by decide]
  norm_num [WithinThresholds, density, capacity, Thresholds.upper, Thresholds.lower,
    AffineMap.lineMap_apply_ring', T₃]

-- Yet `F'` does not result from inserting `25` into `F` as defined here: holding `25`, segment `0`
-- exceeds its upper threshold, so the root is rebalanced with all `5` elements, and the slots `0`
-- to `2` of `F'` hold `3` of them against a share of `15/8`.
example : ¬ IsInsertion T₃ F 25 F' := by
  rintro ⟨-, j, d, hj, hd, -, hspread⟩
  obtain rfl : j = 0 := by
    by_contra hne
    have := (hj.2 ⟨2, by decide⟩ 30 rfl).1 (by simp; omega)
    omega
  obtain rfl : d = 0 := by
    rcases hd with ⟨rfl, hle⟩ | ⟨-, hd1, -⟩
    · rw [show F.count 1 0 = 4 by decide] at hle
      norm_num [density, capacity, Thresholds.upper, AffineMap.lineMap_apply_ring', T₃] at hle
    · omega
  have h03 := hspread 0 3 (by norm_num) (by decide)
  rw [show F'.occupancy (Finset.Ico (ancestor 1 0 0 * capacity 4 1 0 + 0)
      (ancestor 1 0 0 * capacity 4 1 0 + 3)) = 3 by decide,
    show F.count 0 (ancestor 1 0 0) = 4 by decide] at h03
  norm_num [capacity, abs_lt] at h03

/-! ### Sizes of families -/

/-- Slots holding their own indices hold the list of the indices. -/
private theorem reduceOption_ofFn_some (n : ℕ) :
    (List.ofFn fun p : Fin n => some (p : ℕ)).reduceOption =
      List.ofFn fun p : Fin n => (p : ℕ) := by
  rw [show (fun p : Fin n => some (p : ℕ)) = some ∘ fun p : Fin n => (p : ℕ) from rfl,
    ← List.map_ofFn]
  rw [List.reduceOption, List.filterMap_map]
  exact List.filterMap_some

/-- The array of `s * 2 ^ h` slots in which slot `p` holds `p`. -/
private def full (s h : ℕ) : PackedMemoryArray ℕ s h :=
  ⟨fun p => some p, by
    rw [reduceOption_ofFn_some]
    exact List.sortedLE_ofFn_iff.mpr fun a b (hab : a ≤ b) => (hab : a.1 ≤ b.1)⟩

private theorem length_full (s h : ℕ) : (full s h).elements.length = s * 2 ^ h := by
  show (List.ofFn fun p : Fin (s * 2 ^ h) => some (p : ℕ)).reduceOption.length = s * 2 ^ h
  rw [reduceOption_ofFn_some, List.length_ofFn]

-- Full arrays with `2 ^ (n + 1)` segments of `n + 1` slots store `N = (n + 1) 2 ^ (n + 1)`
-- elements, and `n + 1` lies between `log N / 2` and `log N / log 2`.
example : IsThetaSized fun n : ℕ => full (n + 1) (n + 1) := by
  have key : ∀ n : ℕ, Real.log (((n + 1) * 2 ^ (n + 1) : ℕ) : ℝ) =
      Real.log ((n : ℝ) + 1) + ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogn (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
  have hlogn' (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  simp only [IsThetaSized, length_full]
  refine ⟨Asymptotics.isTheta_refl _ _,
    Asymptotics.IsBigO.of_bound (1 / Real.log 2) (Filter.Eventually.of_forall fun n => ?_),
    Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun n => ?_)⟩
  · rw [key, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by nlinarith [hlogn n]), div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2]
    push_cast
    nlinarith [hlogn n]
  · rw [key, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hlogn n]),
      abs_of_nonneg (by positivity)]
    push_cast
    nlinarith [hlogn' n]

-- A family whose number of elements stays bounded qualifies whatever its sizes, since the filter
-- is then `⊥`: here every array is `B`, with `2` elements.
example : IsThetaSized fun _ : ℕ => B := by
  have hbot : Filter.comap (fun _ : ℕ => B.elements.length) Filter.atTop = ⊥ :=
    Filter.comap_const_of_notMem (Filter.Ici_mem_atTop (B.elements.length + 1)) (by simp)
  simp only [IsThetaSized, hbot]
  exact ⟨Asymptotics.isTheta_bot, Asymptotics.isTheta_bot⟩

end Cslib.Algorithms.Lean.PackedMemoryArray.Tests
