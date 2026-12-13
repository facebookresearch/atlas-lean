/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PositiveWalkEventPrescription
import Mathlib.Tactic

/-! # A fixed event trace inside strictly contracting mixing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, pp. 36–37; §6.1.1, Definition 6.2, p. 169. Vadhan describes random walks and statistical distance. The finite symmetric kernel and the prescribed transient event deviations are constructed here. -/

namespace PositiveWalkEventPrescriptionTest
open MathlibExt.Probability.PositiveWalkEventPrescription

example : MathlibExt.Probability.PositiveWalkEventPrescription.dist
    (fun b : Bool ↦ if b then 3/4 else 1/4) (1/2) = 1/4 := by
  norm_num [MathlibExt.Probability.PositiveWalkEventPrescription.dist,
    MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool]

end PositiveWalkEventPrescriptionTest
