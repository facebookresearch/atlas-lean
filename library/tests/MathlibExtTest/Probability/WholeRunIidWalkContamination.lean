/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WholeRunIidWalkContamination
import Mathlib.Tactic

/-! # Stationary traffic in a mixture with whole iid runs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37; §2.3.1, independent draws, p. 24. Vadhan discusses independent samples and finite walk transitions. The whole-trajectory mixture and its two- and three-site identifiability criterion are proved here. -/

namespace WholeRunIidWalkContaminationTest
open MathlibExt.Probability.WholeRunIidWalkContamination
example : triple (fun _ : Unit ↦ 1/2) (fun _ _ ↦ 1/3) (1/2) () () ()=25/144 := by
  norm_num [triple]
end WholeRunIidWalkContaminationTest
