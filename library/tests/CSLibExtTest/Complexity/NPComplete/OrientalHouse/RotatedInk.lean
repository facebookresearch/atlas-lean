/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Complexity.NPComplete.OrientalHouse.RotatedInk

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open Block RotatedInk

-- The first forced cell has corner index two before the tile is rotated.
example (P : Plan) (bond : Point → Point → Prop) (a : P.Arm × Net.Track) :
    (seed P bond a 4).2 + 1 = dir P a := by
  change P.angle (P.numbering.symm a).1 + 2 + 1 = P.angle (P.numbering.symm a).1 + 3
  rw [add_assoc]
  rfl

-- In the closed contour the cut goes east from finish to start.
example (P : Plan) (bond : Point → Point → Prop) (pre) (hp : InkTransfer.PreRule pre)
    (U) (steps : Preserves P bond) (read : Reads P bond pre U) :
    ∃ z, (P.mat bond).atCorner z = corner Stamp.cutBlock 0 ∧ (P.mat bond).arrow z = 1 := by
  obtain ⟨z, -, a, b, -⟩ := transfer P bond pre hp U steps read
  rw [Sewing.next_corner, a, Stamp.cut_position.2.2] at b
  exact ⟨z, a, (show Function.Injective delta by unfold Function.Injective; decide)
    (add_left_cancel b)⟩
