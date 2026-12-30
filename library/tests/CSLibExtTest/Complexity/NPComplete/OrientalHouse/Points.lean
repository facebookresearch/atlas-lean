/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Points

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (bond) (j) : let x := P.mark bond j
    P.coreAt x.1.val x.2 markAt := (P.mark_iff _ bond).mpr ⟨j, rfl⟩
