/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.SchurSiegelSmythSmith2024UpperBoundWanted

/-!
# A consequence of Smith's strict upper bound
-/

namespace MathlibExtTest.NumberTheory.Height.SchurSiegelSmythSmith2024UpperBoundWanted

open MathlibExt.NumberTheory.SchurSiegelSmyth

example : {z : ℂ | IsTotallyPositive z ∧ absoluteTrace z < (19 / 10 : ℝ)}.Infinite := by
  intro h
  have h₁ : IsAdmissible (19 / 10) := ⟨by norm_num, h⟩
  have h₂ := (coe_le_schurSiegelSmythConstant h₁).trans_lt smith2024UpperBound_wanted
  have h₃ := EReal.coe_lt_coe_iff.mp h₂
  norm_num at h₃

end MathlibExtTest.NumberTheory.Height.SchurSiegelSmythSmith2024UpperBoundWanted
