/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.FactorReplacement

/-! # Exact edits, empty factors and repeated letters -/

open Cslib.Language

-- Inserting the empty factor at the start can produce the marker even from the empty input.
example : [true] ∈ replaceOneFactor ({[]} : Language Bool) {[]} {[true]} :=
  ⟨[], [], [true], [], rfl, rfl, rfl, rfl⟩

-- Delete one marker, not every marker.
example : [false, true] ∈ replaceOneFactor ({[true, false, true]} : Language Bool) {[true]} {[]} :=
  ⟨[], [true], [], [false, true], rfl, rfl, rfl, rfl⟩

-- There is no deletion if the input contains no occurrence of the marker.
example : [] ∉ replaceOneFactor ({[]} : Language Bool) {[true]} {[]} := by
  rintro ⟨x, u, v, y, hu, _, hin, _⟩
  change u = [true] at hu
  change x ++ u ++ y = [] at hin
  subst u
  simp at hin

-- One source factor can be replaced by a longer, unrelated word.
example : [1, 7, 7, 7, 4] ∈ replaceOneFactor ({[1, 2, 3, 4]} : Language ℕ) {[2, 3]} {[7, 7, 7]} :=
  ⟨[1], [2, 3], [7, 7, 7], [4], rfl, rfl, rfl, rfl⟩

example (U : Language ℕ) {L V : Language ℕ} (hL : L.IsRegular) (hV : V.IsRegular) :
    (replaceOneFactor L U V).IsRegular := IsRegular.replaceOneFactor hL U hV
