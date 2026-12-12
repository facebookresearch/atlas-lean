/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversePortOmissionMasses
import Mathlib.Tactic

/-! # Parallel-port weights from omitted-reverse return indicators

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37; §4.4, reverse port indices, pp. 119–120. Vadhan uses an edge rotation to identify the reverse port. The omission probe, the recovery on parallel edges and the singleton ambiguity are derived here. -/

namespace ReversePortOmissionMassesTest
open MathlibExt.Probability.ReversePortOmissionMasses
example : reading (3/4) (1/4)=2/3 ∧ reading (3/4) (1/2)=1/2 ∧ reading (1/4) (1/4)=0 := by
  norm_num [reading]
end ReversePortOmissionMassesTest
