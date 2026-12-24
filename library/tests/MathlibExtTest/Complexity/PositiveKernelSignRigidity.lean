/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PositiveKernelSignRigidity
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis Finset
open scoped BigOperators

example {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (K : J → I → ℝ)
    (full : ∀ j i, 0 < K j i) (w : J → ℝ) (hw : ∀ j, 0 < w j) (f : I → ℝ)
    (i k : I) (hi : f i < 0) (hk : 0 < f k) :
    (∑ j, w j * |∑ l, K j l * f l| ^ (2 : ℝ)) < ∑ j, w j * abs (∑ l, K j l * |f l|) ^ (2 : ℝ) := by
  have r := positive_kernel_sign_rigidity K (fun j l => (full j l).le) w hw f 2 (by norm_num)
  refine lt_of_le_of_ne r.1 fun h => ?_
  rcases (r.2.2 full).mp h with pos|neg
  · exact hi.not_ge (pos i)
  · exact hk.not_ge (neg k)
