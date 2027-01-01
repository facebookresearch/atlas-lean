/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedPostCorrespondence

/-! # Boundary cases for bounded Post correspondence -/

open MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec boundedPostCorrespondenceDec :=
  satDec_polyManyOneRed_boundedPostCorrespondence

-- A matching domino cannot make an out-of-range bound well formed.
example : boundedPostCorrespondenceDec
    (bitEncode ((0, [([], [])], 2) : BoundedPostCorrespondenceInstance)) = false := by
  simp [boundedPostCorrespondenceDec, WellFormed]

-- A match using two tiles, neither of which is itself a match.
example : boundedPostCorrespondenceDec
    (bitEncode ((1, [([0], []), ([], [0])], 2) : BoundedPostCorrespondenceInstance)) = true := by
  simp only [boundedPostCorrespondenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], [([0], []), ([], [0])], ⟨by simp, by simp, rfl⟩, le_rfl⟩

example : boundedPostCorrespondenceDec [] = false := rfl
