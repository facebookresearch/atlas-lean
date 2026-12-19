/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PolynomialThresholdChow

open BooleanCube Finset
open scoped BigOperators

-- A zero threshold polynomial is allowed: matching the constant coefficient suffices.
example (n : ℕ) (g : BoolCube n → ℝ) (hg : ∀ x, g x = 1 ∨ g x = -1)
    (h : ∀ S : Finset (Fin n), S.card ≤ 0 →
      boolFourierCoeff n g S = boolFourierCoeff n (fun _ => 1) S) : g = fun _ => 1 := by
  have degree : MultilinearDegreeLE n (fun _ => 0) 0 := by
    intro S _; simp
  simpa using eq_of_chow_parameters (fun _ => 0) g degree hg (by simpa using h)
