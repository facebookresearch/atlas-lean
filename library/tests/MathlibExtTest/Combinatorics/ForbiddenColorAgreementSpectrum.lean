/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ForbiddenColorAgreementSpectrum
import Mathlib.Tactic

/-! # Agreement spectra with a forbidden ordered color pair

Source: the fixed inventories and forbidden ordered pair are defined here, and the integer
disagreement spectrum is derived here. -/

namespace ForbiddenColorAgreementSpectrumTest
open MathlibExt.Combinatorics.ForbiddenColorAgreementSpectrum

example : admits 1 1 1 0 ∧ ¬ admits 1 1 1 1 ∧ admits 1 1 1 2 ∧ admits 1 1 1 3 := by
  simp only [MathlibExt.Combinatorics.ForbiddenColorAgreementSpectrum.spectrum 1 1 1 _
    (by decide) (by decide)]; decide

end ForbiddenColorAgreementSpectrumTest
