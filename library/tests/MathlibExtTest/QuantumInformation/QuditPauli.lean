/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.QuantumInformation.QuditPauli
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Finite.Basic

noncomputable section

open MathlibExt.QuantumInformation.QuditPauli

namespace QuditPauliTest

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

-- For `p = 1`, `ω = exp (2 π i) = 1`.
example : omega 1 = 1 := by
  simp [omega, Complex.exp_two_pi_mul_I]

-- `X(a)` sends `|x⟩` to `|x + a⟩`.
example (a x : ZMod 3) : quditX a (x + a) x = 1 := by
  simp [quditX]

-- `X(0)` is the identity.
example : quditX (0 : ZMod 3) = 1 := by
  ext y x
  simp [quditX, Matrix.one_apply]

-- `Z(0)` is the identity.
example : quditZ 3 (0 : ZMod 3) = 1 := by
  simp [quditZ]

-- On zero qudits, `X(a) Z(b)` is the `1 × 1` identity.
example (a b : Fin 0 → ZMod 3) : quditPauli 3 a b = 1 := by
  ext y x
  simp [quditPauli, Matrix.one_apply, Subsingleton.elim y x]

end QuditPauliTest
