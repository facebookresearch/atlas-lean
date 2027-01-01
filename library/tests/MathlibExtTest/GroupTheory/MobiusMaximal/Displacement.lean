/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MobiusMaximal.Displacement

open MobiusMaximal

/-- On a translation the two displacement areas cancel, including on reversed intervals. -/
example (b x y : ℝ) :
    (∫ t in x..y, shift (OrderIso.addRight b) t) +
      (∫ t in (x + b)..(y + b), shift (OrderIso.addRight b).symm t) = 0 := by
  rw [← OrderIso.addRight_apply b x, ← OrderIso.addRight_apply b y, integral_shift_add_symm]
  simp [shift]
