/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeneralizedMinimumDistance

namespace GMDTest
open InformationTheory.GMD Finset

-- Length-three repetition as the inner code, with a single transmitted outer symbol.
private def innerWord (b : Bool) : Fin 3 → Bool := fun _ ↦ b
private def outerWord (b : Bool) : Fin 1 → Bool := fun _ ↦ b
private def majority (y : Fin 3 → Bool) : Bool := decide (2 ≤ #{i | y i = true})
private def outerDecode (w : Fin 1 → Option Bool) : Bool := (w 0).getD false
private def received : Fin 1 → Fin 3 → Bool := fun _ i ↦ decide (i ≠ 0)

-- The first physical symbol is corrupted; the finite threshold decoder still returns true.
example : decode 3 outerWord innerWord majority outerDecode received = true := by
  apply decode_eq (D := 1) <;> decide +kernel

end GMDTest
