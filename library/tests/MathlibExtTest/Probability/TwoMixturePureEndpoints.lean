/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoMixturePureEndpoints
import Mathlib.Tactic

/-! # Extremal latent laws behind two mixed populations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, finite sources and mixtures, pp. 172–174. Vadhan represents finite sources as mixtures. The two-population extrapolation, anchor witnesses and identifiability criterion are proved here. -/

open MathlibExt.Probability.TwoMixturePureEndpoints
namespace TwoMixturePureEndpointsTest
-- Two disjoint point masses interpolate to the fair Boolean law at the midpoint.
example (i : Bool) :
    line (fun b ↦ if b then 1 else 0) (fun b ↦ if b then 0 else 1) (1/2) i=1/2 := by
  cases i <;> norm_num [line, AffineMap.lineMap_apply_module']
end TwoMixturePureEndpointsTest
