/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Ends

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (bond) (a k i) :
    (P.side bond (.jack a k i false)).2 + 2 = (P.side bond (.jack a k i true)).2 := by
  rw [P.jack, P.jack]
  rfl
