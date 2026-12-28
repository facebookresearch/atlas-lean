/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnonymousOddsStepVariation
import Mathlib.Tactic

/-! # Anonymous variation increments under repeated odds tilts

Vadhan defines statistical difference through events. This unlabelled binary odds-tilt experiment
and its mirror ambiguities are derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§6.1.1, Definition 6.2,
p. 169)][vadhan2012pseudorandomness]. -/

namespace AnonymousOddsStepVariationTest
open MathlibExt.Probability.AnonymousOddsStepVariation

example : steps 2 1 1=(1/6,2/15) ∧ steps 2 1 (1/4)=(2/15,1/6) := by norm_num [steps]

end AnonymousOddsStepVariationTest
