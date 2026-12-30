/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OneExtraBlockDenominatorHoles
import Mathlib.Tactic

/-! # Residue holes for a flat two-block population

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, Definition 6.26, p. 189. Vadhan defines block sources through conditional entropy bounds. The finite-ticket denominator spectrum with one extra first label is derived here. -/

namespace OneExtraBlockDenominatorHolesTest
open MathlibExt.InformationTheory.OneExtraBlockDenominatorHoles

example : fits 4 2 10 ∧ ¬ fits 4 2 11 := by
  constructor
  · exact (MathlibExt.InformationTheory.OneExtraBlockDenominatorHoles.spectrum 4 2 2 2 (by decide) (by decide)).mpr (by decide)
  · intro h; have k := (MathlibExt.InformationTheory.OneExtraBlockDenominatorHoles.spectrum 4 2 2 3 (by decide) (by decide)).mp h
    omega

end OneExtraBlockDenominatorHolesTest
