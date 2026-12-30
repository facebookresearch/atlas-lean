/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.IsoRecursive.Termination

/-!
# Tests for call-by-value termination with iso-recursive types
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive.Tests.Termination

example {v : Tm} (hv : Value v) : Terminates v := ⟨v, .refl, hv⟩

example {v : Tm} (hv : Value v) : Terminates (.unfold (.fold v)) :=
  ⟨v, .single (.unfoldFold hv), hv⟩

-- A free variable is stuck, not a value.
example : ¬ Terminates (.var 0) := by
  rintro ⟨v, hs, hv⟩
  rcases hs.cases_head with rfl | ⟨_, h, _⟩
  · cases hv
  · cases h

end Cslib.Languages.LambdaCalculus.IsoRecursive.Tests.Termination
