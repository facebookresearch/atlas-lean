/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.IntegerPresentation

/-!
# Tests for `CSLibExt.Computability.Decidability.IntegerPresentation`

The codes `4` and `5` stand for `2` and `-3`. With integer coefficients coded by
`intPresentation`, the input with one unknown and no terms is an instance and a yes-instance, and
the input with no unknowns and no terms is not an instance.
-/

namespace CSLibExtTest.Computability.Decidability.IntegerPresentation

open Cslib.Decidability.HilbertTenth

example : intPresentation.val 4 = some 2 := rfl

example : intPresentation.val 5 = some (-3) := rfl

example : H10Input.IsInstance (⊤ : Subring ℤ) (intPresentation.toCoding.restrict ⊤) (1, []) :=
  ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩

example : H10Input.IsYes (⊤ : Subring ℤ) (intPresentation.toCoding.restrict ⊤) (1, []) :=
  ⟨fun _ => 0, by simp [H10Input.poly]⟩

example : ¬ H10Input.IsInstance (⊤ : Subring ℤ) (intPresentation.toCoding.restrict ⊤) (0, []) :=
  fun h => absurd h.1 (by decide)

end CSLibExtTest.Computability.Decidability.IntegerPresentation
