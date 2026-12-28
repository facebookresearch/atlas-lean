/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FallingFactorialTicketRegistration
import Mathlib.Tactic

/-!
# Independent calibration of falling-factorial ticket reports (tests)

## References

* [S. P. Vadhan, *Pseudorandomness* (§6.1.2, p. 173)][vadhan2012pseudorandomness]
-/

namespace FallingFactorialTicketRegistrationTest
open MathlibExt.InformationTheory.FallingFactorialTicketRegistration

example : scan 5 2 3 4 1 2 3=(11,62,243) := by norm_num [scan]

end FallingFactorialTicketRegistrationTest
