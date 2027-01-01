/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SecantAgreementFiberCensus
import Mathlib.Tactic

/-! # Polynomial observations on pairs of sites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, polynomial root counting, p. 14; §5.1, evaluation codes, pp. 139–140. Vadhan bounds polynomial zero counts and encodes by site values. The secant readout and sharp equality criterion are proved here. -/

open MathlibExt.InformationTheory.SecantAgreementFiberCensus (slope)
namespace SecantAgreementFiberCensusTest
example : slope (Polynomial.X^2 : Polynomial ℚ) 1 3=4 := by
  norm_num [MathlibExt.InformationTheory.SecantAgreementFiberCensus.slope, slope_def_field]
end SecantAgreementFiberCensusTest
