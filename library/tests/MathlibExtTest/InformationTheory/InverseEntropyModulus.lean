/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InverseEntropyModulus

/-! # Interior and endpoint checks for the inverse entropy modulus -/

namespace MathlibExtTest.InformationTheory.InverseEntropyModulus

open Real MathlibExt.InformationTheory.InverseEntropyModulus

-- Both arguments are strictly inside the ternary branch [0,2/3].
example : (1 / 18 : ℝ) ≤ qaryEntropy 3 (1 / 3) - qaryEntropy 3 (1 / 6) := by
  have h := sq_le_qaryEntropy_sub (q := 3) (a := 1 / 6) (b := 1 / 3)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
  linarith

-- Across the full binary branch the entropy gain is log 2, including the endpoint at zero.
example : (1 / 2 : ℝ) ≤ log 2 := by
  have h := sq_le_qaryEntropy_sub (q := 2) (a := 0) (b := 2⁻¹)
    (by decide) le_rfl (by norm_num) (by norm_num)
  rw [qaryEntropy_two, binEntropy_two_inv, binEntropy_zero] at h
  linarith

-- At normalized entropy one the upper preimage is the binary peak, even though the inverse
-- does not have a finite derivative there.
example {a u : ℝ} (ha : a ∈ Set.Icc 0 (1 / 2)) (hu : binEntropy a / log 2 = u) (hu1 : u ≤ 1) :
    1 / 2 - a ≤ √((1 - u) * log 2 / 2) := by
  apply preimage_sub_le_sqrt (q := 2) (by decide) (by norm_num at ha ⊢; exact ha)
    (by constructor <;> norm_num) (by simpa [qaryEntropy_two] using hu) _ hu1
  simp [qaryEntropy_two, one_div, (log_pos one_lt_two).ne']

end MathlibExtTest.InformationTheory.InverseEntropyModulus
