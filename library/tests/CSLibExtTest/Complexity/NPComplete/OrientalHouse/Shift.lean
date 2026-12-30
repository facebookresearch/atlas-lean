/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Shift

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Plan

-- There are four links on every joining segment irrespective of the masks.
example (P : Plan) (e : P.Edge) (h : P.Join e.val) : (P.drawing.circuit.wire e).count = 4 := by
  rw [P.join_kind h]
  rfl
