/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExactSparseFourierQueries

open BooleanCube Finset
open scoped BigOperators

-- The same fixed list distinguishes the entire class, including constant tables.
example (n : ℕ) : ∃ Q : Finset (BoolCube n), Q.card ≤ 4*(2*1*n+1)^2 ∧
    ∀ f g : BoolCube n → ℝ, (univ.filter (fun S => boolFourierCoeff n f S ≠ 0)).card ≤ 1 →
      (univ.filter (fun S => boolFourierCoeff n g S ≠ 0)).card ≤ 1 →
      (∀ x ∈ Q, f x = g x) → f = g := exists_sparse_fourier_query_set n 1
