/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BregmanPermanent

open Finset Matrix InformationTheory

-- A permutation matrix with exactly one allowed column in each row attains the bound.
example (n : ℕ) : let A : Matrix (Fin n) (Fin n) ℕ := 1
    (A.permanent : ℝ) = ∏ i, (Nat.factorial (∑ j, A i j) : ℝ) ^ (((∑ j, A i j : ℕ) : ℝ)⁻¹) := by
  intro A
  simp [A, Matrix.one_apply]
