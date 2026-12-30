/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Physical

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (pre : Before) :
    ∃ edge, RotatedInk.Reads P (P.full edge) pre (P.inkAt pre) := by
  obtain ⟨edge, h⟩ := P.fill
  exact ⟨edge, P.white_read pre edge h⟩
