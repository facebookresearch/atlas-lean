/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EndpointClockTiltResponse
import Mathlib.Tactic

/-! # Discount response of an endpoint clock

The identity and the inequality are the weighted Chebyshev sum inequality, with its double-sum
identity. -/

open MathlibExt.Probability.EndpointClockTiltResponse
namespace EndpointClockTiltResponseTest
-- Two equally weighted endpoint histories of lengths 0 and 1 give mean 2/3 at factor 2.
example : duration (fun _ : Bool ↦ 1) Bool.toNat 2=2/3 := by norm_num [duration,Fintype.sum_bool]
end EndpointClockTiltResponseTest
