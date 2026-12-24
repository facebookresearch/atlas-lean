/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomWalshJointLaplace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example (n : ℕ) (S T : Finset (Fin n)) (h : S ≠ T) (u : ℝ) :
    (𝔼 b : BoolCube n → Bool, exp (u*boolFourierCoeff n (fun x => cubeVal (b x)) S+
        u*boolFourierCoeff n (fun x => cubeVal (b x)) T)) =
      cosh ((u+u)/(2:ℝ)^n)^(Fintype.card (BoolCube n)/2) := by
  simpa using (random_walsh_joint_laplace n).2 S T h u u
