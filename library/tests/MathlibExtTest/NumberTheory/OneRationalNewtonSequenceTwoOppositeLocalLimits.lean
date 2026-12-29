/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OneRationalNewtonSequenceTwoOppositeLocalLimits

open MetaMathlibExt Filter Topology

example : Tendsto (fun n ↦ (((fun x : ℚ ↦ (x+x⁻¹)/2)^[n] 2 : ℚ) : ℚ_[3])) atTop (𝓝 (-1)) :=
  one_rational_newton_sequence_two_opposite_local_limits.2.2.2.1
