/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IsolatedPrefixSwapCharges
import Mathlib.Tactic

/-! # Prefix certificates for a binary transposition layer

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates where words disagree. The neighboring-transposition channel and its exact report-specific charge are proved here. -/

namespace IsolatedPrefixSwapChargesTest
open MathlibExt.InformationTheory.IsolatedPrefixSwapCharges
example : Script 2 [(true,false),(false,true),(false,true),(true,false)] :=
  Script.swap true (Script.swap false Script.nil)
end IsolatedPrefixSwapChargesTest
