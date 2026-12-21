/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoPhaseInspectionSpacing
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let tail := fun d : ℕ => (1/2:ℝ)^4*(((∑ i∈range 8,
      (if i<4 then (1/3:ℝ) else 1)*(if (i+d)%8<4 then (1/2:ℝ) else 1)))/8)
    tail 2=tail 6 ∧ tail 2≠tail 3 := by
  intro tail
  have h := two_phase_inspection_spacing 8 (by decide) (1/2) (1/3) (1/2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
    2 (by decide) (by decide)
  have v := h.2.2.2; have a := (v 6 (by decide) (by decide)).mpr (Or.inr (by decide))
  have b := (v 3 (by decide) (by decide)).not.mpr (by decide)
  simpa only [tail,show 8/2=4 by decide,show 4%8=4 by decide,show 4/8=0 by decide,pow_zero,
    Nat.cast_ofNat,mul_one] using And.intro a b
