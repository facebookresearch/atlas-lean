/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecificGroups.RubiksCube
import Mathlib.Order.Interval.Finset.Nat

/-! # Tests for the Rubik's cube group -/

namespace MathlibExt.GroupTheory.RubiksCube.Tests

open MathlibExt.GroupTheory.RubiksCube

-- There are 48 movable facelets: 24 corner facelets and 24 edge facelets.
example : Fintype.card Facelet = 48 := card_facelet

example : (Finset.univ.filter fun x : Facelet => x.1.2.2.1 ≠ 1 ∧ x.1.2.2.2 ≠ 1).card = 24 := by
  decide

example : (Finset.univ.filter fun x : Facelet => x.1.2.2.1 = 1 ∨ x.1.2.2.2 = 1).card = 24 := by
  decide

-- Clockwise as seen from outside each face. `U` takes the top-middle facelet of the Front face
-- (normal `-1`, at height `2` and middle `0`-coordinate `1`) to the top-middle facelet of the
-- Left face (normal `-0`).
example : U ⟨(1, false, 2, 1), by decide⟩ = ⟨(0, false, 1, 2), by decide⟩ := by
  decide

-- `R` takes the right-middle facelet of the Front face to the front-middle facelet of the Up face.
example : R ⟨(1, false, 1, 2), by decide⟩ = ⟨(2, true, 2, 1), by decide⟩ := by
  decide

-- `F` takes the front-middle facelet of the Up face to the front-middle facelet of the Right face.
example : F ⟨(2, true, 1, 0), by decide⟩ = ⟨(0, true, 0, 1), by decide⟩ := by
  decide

-- A face turn has order 4 and moves exactly the 20 facelets of its layer.
example : U ^ 4 = 1 ∧ U ^ 2 ≠ 1 := by
  decide

example : (Finset.univ.filter fun x : Facelet => R x ≠ x).card = 20 := by
  decide

-- Opposite face turns commute; adjacent ones do not.
example : U * D = D * U := by
  decide

example : U * R ≠ R * U := by
  decide

-- The six turns are distinct, and they lie in the group, which is therefore not trivial.
example : [U, D, L, R, F, B].Nodup := by
  decide

example : U ∈ rubiksCubeGroup ∧ B ∈ rubiksCubeGroup :=
  ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩

example : rubiksCubeGroup ≠ ⊥ := by
  intro h
  have hU : U ∈ rubiksCubeGroup := Subgroup.subset_closure (by simp)
  rw [h, Subgroup.mem_bot] at hU
  exact absurd hU (by decide)

/-! The six turns match the generators of the standard presentation of the cube group in GAP
(M. Schönert, *Analyzing Rubik's Cube with GAP*, in the GAP documentation's examples), whose
facelets are numbered `1` to `48`, after one relabeling of the facelets. -/

/-- The GAP number of each facelet. -/
private def gapLabels : List (Sticker × ℕ) :=
  [((2, true, 0, 2), 1), ((2, true, 1, 2), 2), ((2, true, 2, 2), 3), ((2, true, 0, 1), 4),
   ((2, true, 2, 1), 5), ((2, true, 0, 0), 6), ((2, true, 1, 0), 7), ((2, true, 2, 0), 8),
   ((0, false, 2, 2), 9), ((0, false, 1, 2), 10), ((0, false, 0, 2), 11), ((0, false, 2, 1), 12),
   ((0, false, 0, 1), 13), ((0, false, 2, 0), 14), ((0, false, 1, 0), 15),
   ((0, false, 0, 0), 16), ((1, false, 2, 0), 17), ((1, false, 2, 1), 18),
   ((1, false, 2, 2), 19), ((1, false, 1, 0), 20), ((1, false, 1, 2), 21),
   ((1, false, 0, 0), 22), ((1, false, 0, 1), 23), ((1, false, 0, 2), 24), ((0, true, 0, 2), 25),
   ((0, true, 1, 2), 26), ((0, true, 2, 2), 27), ((0, true, 0, 1), 28), ((0, true, 2, 1), 29),
   ((0, true, 0, 0), 30), ((0, true, 1, 0), 31), ((0, true, 2, 0), 32), ((1, true, 2, 2), 33),
   ((1, true, 2, 1), 34), ((1, true, 2, 0), 35), ((1, true, 1, 2), 36), ((1, true, 1, 0), 37),
   ((1, true, 0, 2), 38), ((1, true, 0, 1), 39), ((1, true, 0, 0), 40), ((2, false, 0, 0), 41),
   ((2, false, 1, 0), 42), ((2, false, 2, 0), 43), ((2, false, 0, 1), 44),
   ((2, false, 2, 1), 45), ((2, false, 0, 2), 46), ((2, false, 1, 2), 47), ((2, false, 2, 2), 48)]

private def gapLabel (x : Sticker) : ℕ := (gapLabels.lookup x).getD 0

/-- The permutation of `ℕ` given by a list of disjoint cycles. -/
private def ofCycles (cycles : List (List ℕ)) (i : ℕ) : ℕ :=
  match cycles.find? (·.contains i) with
  | some c => (c ++ c.take 1).getD ((c.idxOf i) + 1) i
  | none => i

private def gapU : ℕ → ℕ :=
  ofCycles [[1, 3, 8, 6], [2, 5, 7, 4], [9, 33, 25, 17], [10, 34, 26, 18], [11, 35, 27, 19]]

private def gapL : ℕ → ℕ :=
  ofCycles [[9, 11, 16, 14], [10, 13, 15, 12], [1, 17, 41, 40], [4, 20, 44, 37], [6, 22, 46, 35]]

private def gapF : ℕ → ℕ :=
  ofCycles [[17, 19, 24, 22], [18, 21, 23, 20], [6, 25, 43, 16], [7, 28, 42, 13], [8, 30, 41, 11]]

private def gapR : ℕ → ℕ :=
  ofCycles [[25, 27, 32, 30], [26, 29, 31, 28], [3, 38, 43, 19], [5, 36, 45, 21], [8, 33, 48, 24]]

private def gapB : ℕ → ℕ :=
  ofCycles [[33, 35, 40, 38], [34, 37, 39, 36], [3, 9, 46, 32], [2, 12, 47, 29], [1, 14, 48, 27]]

private def gapD : ℕ → ℕ :=
  ofCycles
    [[41, 43, 48, 46], [42, 45, 47, 44], [14, 22, 30, 38], [15, 23, 31, 39], [16, 24, 32, 40]]

-- The relabeling is a bijection onto `{1, …, 48}`.
example : (Finset.univ.image fun x : Facelet => gapLabel x.1) = Finset.Icc 1 48 := by
  decide

-- Each turn corresponds to the GAP generator of the same face.
example : ∀ x : Facelet,
    gapLabel (U x).1 = gapU (gapLabel x.1) ∧ gapLabel (L x).1 = gapL (gapLabel x.1) ∧
      gapLabel (F x).1 = gapF (gapLabel x.1) ∧ gapLabel (R x).1 = gapR (gapLabel x.1) ∧
      gapLabel (B x).1 = gapB (gapLabel x.1) ∧ gapLabel (D x).1 = gapD (gapLabel x.1) := by
  decide

end MathlibExt.GroupTheory.RubiksCube.Tests
