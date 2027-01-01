/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Stubs

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (bond) (i t) :
    (P.parts bond).across (P.stub bond (P.key ⟨i, t⟩)) = P.stub bond (P.key ⟨i, t⟩) := by
  rw [P.stub_key]
  exact ((P.parts bond).lift_eq i (P.localStop i t)).trans
    (congrArg ((P.parts bond).corner i) (P.free i t))
