/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity

open scoped Topology

-- The least allowed parameters give regularity six and divisibility by four.
example : Filter.Tendsto
    (fun X : ℕ => (((Finset.range (X + 1)).filter
      (fun n => 4 ∣ MetaMathlibExt.regularOverpartitionCount 6 n)).card : ℝ) / (X : ℝ))
    Filter.atTop (𝓝 1) :=
  MetaMathlibExt.regularOverpartition_three_mul_two_power_density 2 1 (by decide) (by decide)
