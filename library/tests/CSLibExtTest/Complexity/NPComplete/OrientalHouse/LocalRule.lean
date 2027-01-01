/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.LocalRule

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- Neither end of a join can contribute to an exact-one count.
example (P : Plan) (e : P.Edge) (h : P.Join e.val) : P.gate e.val.a = false ∧
    P.gate e.val.b = false := by
  have eq := P.join_kind h
  exact ⟨congrArg Wire.left eq, congrArg Wire.right eq⟩
