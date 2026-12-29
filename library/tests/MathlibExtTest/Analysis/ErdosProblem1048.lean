/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1048

/-!
# Tests for the proved cases of Erdős problem 1048

* The closed unit sublevel set of `z³ - 8` has exactly three connected components.
* For `n = 1` the closed unit sublevel set of `z - r` is a single component.
-/

namespace MathlibExtTest.Analysis.ErdosProblem1048

open Polynomial MathlibExt.Analysis.ErdosProblem1048Wanted

/-- The closed unit sublevel set of `z³ - 8` has exactly three connected components. -/
example : {S : Set ℂ | ∃ z ∈ levelSet ((X : ℂ[X]) ^ 3 - C (((2 : ℝ) : ℂ) ^ 3)),
    S = connectedComponentIn (levelSet ((X : ℂ[X]) ^ 3 - C (((2 : ℝ) : ℂ) ^ 3))) z}.ncard = 3 :=
  componentCount_holds 2 one_lt_two 3 (by norm_num) _ rfl

/-- For `n = 1` the closed unit sublevel set of `z - r` is a single component. -/
example (r : ℝ) (hr : 1 < r) :
    {S : Set ℂ | ∃ z ∈ levelSet ((X : ℂ[X]) ^ 1 - C ((r : ℂ) ^ 1)),
      S = connectedComponentIn (levelSet ((X : ℂ[X]) ^ 1 - C ((r : ℂ) ^ 1))) z}.ncard = 1 :=
  componentCount_holds r hr 1 le_rfl _ rfl

end MathlibExtTest.Analysis.ErdosProblem1048
