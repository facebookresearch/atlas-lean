/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.OrderedLeafAttachment

/-! # Small ordered leaf attachment examples -/

open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics.OrderedLeafAttachment

-- The lower and upper endpoints are excluded. In particular the first entry has no choice.
example (x : Entry 1) : x.val = 0 := by
  obtain ⟨x, hx, hy⟩ := x
  dsimp
  omega

example : Fintype.card (Entry 2) = 3 := by decide

example : (encodeOLA 2 (.node (.leaf 1) (.leaf 0))).1 0 = 0 := by decide

-- First attach above the root, then above the same internal node below the new root,
-- and finally at a pendant edge. No child ordering is part of the answer.
private def olaSample : PlaneTree.On (Finset.range 5) :=
  ⟨.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 3)) (.node (.leaf 2) (.leaf 4)), by decide⟩

private def olaFive : Code 5 := fun j =>
  ⟨if j.val = 0 then 0 else if j.val = 3 then 2 else -1, by
    simp only [Set.mem_Ioo]
    split_ifs <;> omega⟩

example : (indexClades olaSample.val {}).2.2.splits = [-2, -4, -3, -1] := by decide
example : ∀ j, (encodeOLA 5 olaSample.val).1 j = (olaFive j).val := by decide
example : (encodeOLA 5 olaSample.val).2 = 27 := by decide
example : (decodeOLA olaFive).work = 18 := by decide
example : (decodeOLA olaFive).links (-2) = none := by decide
example : (decodeOLA olaFive).links (-3) = some (-2, -4) := by decide
example : (decodeOLA olaFive).links 1 = some (-1, 0) := by decide
example : ∀ j : Fin 9, (decodeOLA olaFive).links (j.val - 4 : ℤ) =
    (indexClades olaSample.val {}).2.2.links (j.val - 4 : ℤ) := by decide

example : restrictLeavesBelow 0 olaSample.val = none := by decide
example : restrictLeavesBelow 1 olaSample.val = some (.leaf 0) := by decide
example : restrictLeavesBelow 3 olaSample.val =
    some (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) := by decide
example : (encodeOLA 3 (.node (.leaf 2) (.node (.leaf 0) (.leaf 1)))).1 1 =
    (encodeOLA 5 olaSample.val).1 1 := by decide

-- A repeated slot keeps the last draw. An unvisited one retains its initial value.
example : (resampleOLA olaFive (fun _ : Fin 2 => 3)
    (fun u => ⟨if u.val = 0 then 1 else -3, by
      simp only [Set.mem_Ioo]; split <;> decide⟩) 3).val = -3 := by decide
example : (resampleOLA olaFive (fun _ : Fin 2 => 3)
    (fun _ => ⟨0, by decide⟩) 1).val = -1 := by decide

example : CoversFreeEntries (n := 2) (t := 0) Fin.elim0 := by
  intro j hj
  omega

example : ¬ CoversFreeEntries (n := 5) (fun _ : Fin 3 => 1) := by
  intro h
  obtain ⟨_, he⟩ := h 2 (by decide)
  exact (show (1 : Fin 4) ≠ 2 by decide) he

example : CoversFreeEntries (n := 5) (fun u : Fin 3 => u.succ) := by
  intro j hj
  exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
