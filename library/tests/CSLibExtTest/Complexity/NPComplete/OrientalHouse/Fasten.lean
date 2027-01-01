/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Fasten

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) : ∃ edge, (P.mat (P.full edge)).seams.Forest := by
  obtain ⟨edge, h⟩ := P.fill
  exact ⟨edge, (P.labels edge h).1⟩
