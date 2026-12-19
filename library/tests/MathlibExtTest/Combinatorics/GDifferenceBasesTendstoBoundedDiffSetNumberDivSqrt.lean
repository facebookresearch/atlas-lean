/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GDifferenceBasesTendstoBoundedDiffSetNumberDivSqrt

namespace MathlibExtTest.Combinatorics.GDifferenceBases

open Filter Topology MetaMathlibExt

example :
    Tendsto (fun n : ℕ => (boundedDiffSetNumber 1 n : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
  simpa using tendsto_boundedDiffSetNumber_div_sqrt 1 one_pos

#check @MetaMathlibExt.boundedDiffSetNumber_le_one_add_mul_sqrt
#check @MetaMathlibExt.tendsto_boundedDiffSetNumber_div_sqrt
#print axioms MetaMathlibExt.boundedDiffSetNumber_le_one_add_mul_sqrt
#print axioms MetaMathlibExt.tendsto_boundedDiffSetNumber_div_sqrt

end MathlibExtTest.Combinatorics.GDifferenceBases
