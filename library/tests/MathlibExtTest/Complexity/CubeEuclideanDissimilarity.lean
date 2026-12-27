/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeEuclideanDissimilarity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (d : BoolCube n → ℝ) (h : d (fun _ => true) = 0)
    (S : Finset (Fin n)) (ns : S ≠ ∅) (bad : 0 < boolFourierCoeff n d S) :
    ¬ ∃ (k : ℕ) (g : Fin k → BoolCube n → ℝ),
      ∀ x y, d (cubeMul x y) = ∑ i, (g i x - g i y)^2 := by
  intro fit
  exact bad.not_ge (((cube_euclidean_dissimilarity d h).2.1.mp fit) S ns)
