/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Partition

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- The diagonal alone fixes the readout at a free signal.
example (P : Plan) (a : Point → Point → Bool) (x : P.Edge × Bool)
    (h : P.gate (P.drawing.point x) = false) :
    P.endValue a x = a (P.drawing.point x) (P.drawing.point x) := by
  simp [Plan.endValue, h]
