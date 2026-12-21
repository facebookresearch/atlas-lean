/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourPointRegularity

open BooleanCube Finset
open scoped BigOperators

-- At zero bias the four-point correlation is at most the independent baseline.
example {n : ℕ} (f : BoolCube n → ℝ) (zero : ∀ S : Finset (Fin n), S.Nonempty →
    |boolFourierCoeff n f S| ≤ 0) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x * f y * f z * f (cubeMul (cubeMul x y) z)) ≤ (𝔼 x, f x)^4 := by
  simpa using (four_point_regularity f (le_refl 0)).1 zero
