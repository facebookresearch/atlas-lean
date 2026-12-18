/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MasseyAverageWeight

open InformationTheory

-- A family whose only word consists entirely of ones attains the high-density endpoint.
example : let C : Finset (Fin 3 → Bool) := {fun _ => true}
    (C.card : ℝ) ≤ Real.exp (3 * Real.binEntropy 1) := by simp

#check massey_average_weight_bound
