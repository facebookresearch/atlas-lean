/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.EntropyStrongConvexity
import Mathlib.Tactic.NormNum

/-!
# Tests for the strong convexity of the entropy

* The midpoint form: `H((x + y)/2) ≤ (H(x) + H(y))/2 - ‖x - y‖₁² / 8` on the simplex.
* The range of the entropy on the simplex `Δ₃` from the uniform point is at most `log 3`.
-/

namespace MathlibExtTest.Analysis.Convex.EntropyStrongConvexity

open MathlibExt.Analysis.Convex.EntropyStrongConvexity
open MathlibExt.Analysis.Convex.MirrorDescentEntropy

example {x y : L1 3} (hx : x ∈ simplex 3) (hy : y ∈ simplex 3) :
    entropy ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
      (entropy x + entropy y) / 2 - ‖x - y‖ ^ 2 / 8 := by
  have h := strongConvexOn_entropy.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  linarith

example {u : L1 3} (hu : u ∈ simplex 3) : entropy u - entropy (uniform 3) ≤ Real.log 3 := by
  exact_mod_cast entropy_sub_entropy_uniform_le (by norm_num) hu

end MathlibExtTest.Analysis.Convex.EntropyStrongConvexity
