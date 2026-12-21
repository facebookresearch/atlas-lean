/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Tetravex
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # The Tetravex reduction and its consequence for hardness -/

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec tetravexDec :=
  satDec_polyManyOneRed_tetravex

example : Cslib.Complexity.NPHard tetravexDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_tetravex

end MetaMathlibExt.Complexity.NPComplete.Tetravex
