/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Templates

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

-- All five legal bit and phase combinations have the same clue positions.
example : ∀ p n b v : Bool,
    (Stamp.literal p n b v).shape = (Stamp.drop p n).shape := by decide

example : (Stamp.drop true false).bottom = some true ∧
    (Stamp.drop false true).top = some false := by decide

example (p : Bool) : (Stamp.drop p true).left = Stamp.start.right ∧
    (Stamp.drop p true).right = Stamp.finish.left := by exact ⟨rfl, rfl⟩

example (y : ℕ) (hy : y < 18) (h : (Stamp.start.mask y).testBit 25) :
    ¬((Stamp.drop false true).mask y).testBit 0 :=
  Stamp.horizontal (t := .start) (u := .drop false true) rfl hy h

example {j : ℕ} (h : ((Stamp.bar true false false true true).mask 17).testBit j) :
    ¬((Stamp.drop true true).mask 0).testBit j :=
  Stamp.vertical (t := .bar true false false true true) (u := .drop true true) rfl h

example : ∃! j, j < 1 ∧ (Stamp.start.mask 8).testBit (11 + j) :=
  Stamp.one_per_gap (as := [3, 3, 3, 2]) (bs := List.replicate 7 2) .start
    (y := 8) (by decide) rfl

example : Stamp.margin.mask 0 = 9587018 ∧ Stamp.margin.mask 17 = 19174036 := by decide
