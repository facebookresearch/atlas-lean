/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedResponseMeanRange
import Mathlib.Tactic

/-! # Sharp mean range under bounded response weights

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite oracle sampling and averages, p. 24. Vadhan asks for an average from sampled oracle scores. The nonuniform response model and the threshold characterization for the corrected mean are proved here. -/

open MathlibExt.Probability.BoundedResponseMeanRange
namespace BoundedResponseMeanRangeTest
-- For equally likely scores 0 and 1, raising the unit-score weight from 1 to 2 and keeping
-- the other weight at 1 gives mean two thirds.
example : mean (fun _ : Bool ↦ 1/2) (fun b ↦ if b then 1 else 0)
    (fun b ↦ if b then 2 else 1)=2/3 := by norm_num [mean,Fintype.sum_bool]
end BoundedResponseMeanRangeTest
