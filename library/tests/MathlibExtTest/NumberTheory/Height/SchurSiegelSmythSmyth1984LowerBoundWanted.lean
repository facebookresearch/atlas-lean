/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.SchurSiegelSmythSmyth1984LowerBoundWanted

/-!
# Consequences of Smyth's lower bound
-/

open MathlibExt.NumberTheory.SchurSiegelSmyth

example : ((7 / 4 : ℝ) : EReal) < schurSiegelSmythConstant := by
  apply lt_of_lt_of_le _ smyth1984LowerBound_wanted
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

example : ∃ ρ : ℝ, IsAdmissible ρ ∧ 177 / 100 < ρ := by
  by_contra! h
  have hu := (schurSiegelSmythConstant_le_iff (b := ((177 / 100 : ℝ) : EReal))).mpr
    (fun c hc => EReal.coe_le_coe_iff.mpr (h c hc))
  have := EReal.coe_le_coe_iff.mp (smyth1984LowerBound_wanted.trans hu)
  norm_num at this
