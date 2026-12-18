/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseFourierConcentration

open BooleanCube Finset
open scoped BigOperators

-- The ℓ¹ bound applies to real-valued targets, not just to signs.
example (n : ℕ) (c : ℝ) : ∃ F : Finset (Finset (Fin n)),
    (F.card : ℝ) ≤ |c| ^ 2 ∧ ∑ S ∈ Fᶜ, boolFourierCoeff n (fun _ => c) S ^ 2 ≤ 1 := by
  have absIte (S : Finset (Fin n)) : |if S = ∅ then c else 0| = if S = ∅ then |c| else 0 := by
    split_ifs <;> simp
  simpa [boolFourierCoeff_const, absIte] using
    exists_sparse_spectrum (n := n) (fun _ => c) (show (0 : ℝ) < 1 by positivity)
