/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeTGraphRamseyThreeIsTheta

/-! # Consequences of the order of growth of the Ramsey number -/

open Asymptotics Filter SimpleGraph
open MathlibExt.Combinatorics.RamseyThreeTWanted

namespace MathlibExtTest.Combinatorics.SimpleGraph.RamseyThreeTGraphRamseyThreeIsTheta

-- Clearing the logarithm gives a quadratic comparison in both directions.
example :
    (fun t : ℕ => (graphRamsey 3 t : ℝ) * Real.log t) =Θ[atTop]
      (fun t : ℕ => (t : ℝ) ^ 2) := by
  refine (graphRamsey_three_isTheta.mul
    (isTheta_refl (fun t : ℕ => Real.log t) atTop)).trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  exact div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast ht : (1 : ℝ) < t)).ne'

end MathlibExtTest.Combinatorics.SimpleGraph.RamseyThreeTGraphRamseyThreeIsTheta
