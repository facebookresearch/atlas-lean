/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.HalfRegular

/-! # Tests for word doubling and regularity -/

namespace Cslib.Language

example {α : Type*} {L : Language α} (hL : L.IsRegular) :
    Language.IsRegular ({w | w ++ w ∈ L} : Language α) := IsRegular.half hL

example {α : Type*} (L : Language α) : [] ∈ half L ↔ [] ∈ L := by simp

example : [false, true] ∈ half ({[false, true, false, true]} : Language Bool) := rfl

-- An equal-length suffix exists, but it is not a second copy of the input.
example : [false] ∉ half ({[false, true]} : Language Bool) := by
  change [false, false] ≠ [false, true]
  decide

end Cslib.Language
