/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConvexCubeNoiseContraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (x y z : BoolCube n) (ne : f y ≠ f z)
    (F : ℝ → ℝ) (strict : StrictConvexOn ℝ Set.univ F) :
    F (boolNoiseOp 0 f x) < boolNoiseOp 0 (F ∘ f) x := by
  have h := convex_cube_noise_contraction 0 (by norm_num) f
  exact lt_of_le_of_ne ((h.1 F strict.convexOn).1 x) (fun eq =>
    ne ((h.2.2 (by norm_num) F strict x).mp eq y z))
