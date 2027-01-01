/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.WhiteMap

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (h) : ¬ P.white (P.atBlock h (0, 0)) := by
  intro hw
  exact hw.2 ⟨h, ⟨0, (P.span_bounds h).1⟩, rfl⟩
