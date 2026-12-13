/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AlternatingEdgeWordStationaryGains
import Mathlib.Tactic

/-! # Stationary flows from alternating edge words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition probabilities, p. 36. Vadhan describes a finite walk using its transition matrix. The missing-loop word experiment with a masked endpoint is derived here. -/

namespace AlternatingEdgeWordStationaryGainsTest
open MathlibExt.Probability.AlternatingEdgeWordStationaryGains

example : readout (1/2) (1/4) (1/8) (1/8) 2 1=1/32 := by norm_num [readout]

end AlternatingEdgeWordStationaryGainsTest
