/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.DigitSpreading

open PadicInt

-- A displacement of 5 has image displacement of norm 1/25.
example [Fact (Nat.Prime 5)] (x : ℤ_[5]) : ‖digitSpread (x + 5) - digitSpread x‖ = 1 / 25 := by
  rw [norm_digitSpread_sub, add_sub_cancel_left]
  have h : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := PadicInt.norm_p
  rw [h]; norm_num

-- Extending by zero off the unit ball gives an honest function on the field.
example {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    HasDerivAt (fun t : ℚ_[p] ↦ if h : ‖t‖ ≤ 1 then (digitSpread (⟨t, h⟩ : ℤ_[p]) : ℚ_[p])
      else 0) 0 (x : ℚ_[p]) := by
  apply (digitSpread_zero_derivative_not_locally_constant x).1
  intro z
  rw [dite_eq_left (show ‖(z : ℚ_[p])‖ ≤ 1 from z.2)]
  rfl
