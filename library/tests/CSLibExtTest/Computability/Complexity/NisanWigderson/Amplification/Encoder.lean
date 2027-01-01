/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Encoder

open Cslib.Complexity.NisanWigderson Cslib.Complexity.NisanWigderson.Amplification

-- The encoder sends the truth table of a function on `ℓ` bits to a table on `A (ℓ + 1)` bits.
example (c ℓ : ℕ) (f : List Bool → Bool) :
    (ampFun c (truthTable f ℓ)).length = 2 ^ (pA c * (ℓ + 1)) :=
  length_ampFun_truthTable c ℓ f

-- The output length factor is `A = 256 c`, so for `c = 1` and `ℓ = 0` the table has `2 ^ 256`
-- entries.
example (f : List Bool → Bool) : (ampFun 1 (truthTable f 0)).length = 2 ^ 256 := by
  rw [length_ampFun_truthTable]
  simp [pA, pM]
