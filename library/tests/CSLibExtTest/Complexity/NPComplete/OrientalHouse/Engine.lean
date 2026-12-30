/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Engine

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (pre : Before) :
    P.inkAt pre (Block.corner Stamp.cutBlock 0) ≠ P.inkAt pre (Block.corner Stamp.cutBlock 1) := by
  rw [(P.at_cut pre).1, (P.at_cut pre).2]
  decide
