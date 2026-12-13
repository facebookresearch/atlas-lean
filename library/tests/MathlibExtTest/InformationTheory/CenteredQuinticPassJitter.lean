/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CenteredQuinticPassJitter
import Mathlib.Tactic

/-! # Repeated centered address jitter for quintic words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan constructs evaluation codes from polynomials. The two-jump real address model, unknown offsets and finite-read calibration are derived here. -/

namespace CenteredQuinticPassJitterTest
open MathlibExt.InformationTheory.CenteredQuinticPassJitter

example : step 1 2 (fun x ↦ x^3) 1=9 := by norm_num [step]

end CenteredQuinticPassJitterTest
