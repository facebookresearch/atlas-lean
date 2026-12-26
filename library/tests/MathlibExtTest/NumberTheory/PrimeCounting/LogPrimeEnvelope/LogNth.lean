/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.LogNth
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Majorant

/-!
# Endpoint, multiplicity and block boundary tests
-/

namespace MetaMathlibExt

-- The first admissible index has predecessor 234057667276344607.
example :
    0.914 * Real.log (Nat.nth Nat.Prime 234057667276344607 : ℝ) ≤
      Real.log (234057667276344608 : ℕ) :=
  mul_log_nthPrime_le_log 234057667276344608 le_rfl

open LogPrimeEnvelope

-- The quotient by one reaches three at offset three. A single jump at
-- offset two is insufficient, whereas two coincident jumps suffice.
example : good 0 4 [1] [] [2] = false := by decide
example : good 0 4 [1] [] [2, 2] = true := by decide

-- At the end of the final block, the extra allowance starts at 1310720.
example : floors pos 1310719 - floors neg 1310719 ≤ 1 + countSteps steps 1310719 := by
  simpa only [ite_eq_right (by decide : ¬1310720 ≤ (1310719 : ℕ)), add_zero] using
    majorant 1310719

example : floors pos 1310720 - floors neg 1310720 ≤ 1 + countSteps steps 1310720 + 1384 := by
  simpa only [ite_eq_left (le_refl (1310720 : ℕ))] using majorant 1310720

end MetaMathlibExt
