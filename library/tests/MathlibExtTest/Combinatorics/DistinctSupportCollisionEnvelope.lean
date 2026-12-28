/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DistinctSupportCollisionEnvelope
import Mathlib.Tactic

/-! # Distinct outputs of a sampler at fixed pair collisions

Vadhan describes sampled output positions and collision probability. This frontier concerns finite
mixtures of integer occupancy profiles at a prescribed average collision count and is derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§3.5.4, Definition 3.29, p. 71; §6.2,
p. 180)][vadhan2012pseudorandomness]. -/

namespace DistinctSupportCollisionEnvelopeTest
open MathlibExt.Combinatorics.DistinctSupportCollisionEnvelope

example : pairs [3,2,2] = 10 ∧ pairs [4,3] = 18 := by norm_num [pairs]

end DistinctSupportCollisionEnvelopeTest
