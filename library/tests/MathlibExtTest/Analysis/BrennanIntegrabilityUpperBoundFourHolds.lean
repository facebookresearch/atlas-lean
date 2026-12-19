/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BrennanIntegrabilityUpperBoundFourHolds

/-!
# Tests for the upper bound on Brennan's exponent
-/

open MathlibExt.Analysis.BrennanIntegrabilityWanted

example {p : ℝ} (hp : 4 < p) : ¬ UniversalIntegrability p := by
  intro h
  have hle : (p : EReal) ≤ B_Bre := le_sSup (s := admissibleExponentSet) ⟨p, h, rfl⟩
  have : (p : EReal) ≤ 4 := hle.trans upperBoundFour_holds
  exact hp.not_ge (EReal.coe_le_coe_iff.mp this)
