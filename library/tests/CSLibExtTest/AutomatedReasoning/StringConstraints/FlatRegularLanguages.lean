/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.AutomatedReasoning.StringConstraints.FlatRegularLanguages

namespace Cslib.Language

open scoped Computability

example : IsFlat (0 : Language Bool) := ⟨[], rfl⟩

example (w : List Bool) : IsFlat ({w} : Language Bool) := by
  exact ⟨[(w, [])], by simp⟩

example :
    IsFlat (({[true]} : Language Bool) *
      (({[false, true]} : Language Bool)∗ * {[false]}) *
      (({[true, true]} : Language Bool)∗ * {[true, false]}) + {[]}) := by
  refine ⟨[([true], [([false, true], [false]), ([true, true], [true, false])]), ([], [])], ?_⟩
  simp [mul_assoc]

end Cslib.Language
