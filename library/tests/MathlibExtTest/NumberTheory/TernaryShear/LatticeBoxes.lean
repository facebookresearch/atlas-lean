/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.LatticeBoxes

/-! # A symmetric box around the standard lattice -/

open MathlibExt.NumberTheory.TernaryShear Matrix

example : ∃ n : IVec, n ≠ 0 ∧ ∀ i, |embed n i| ≤ 2 := by
  obtain ⟨n, hn, h⟩ := box_vector (g := 1) (w := fun _ => 2) (by simp)
    (fun _ => by norm_num) (by norm_num [Fin.prod_univ_three])
  exact ⟨n, hn, by simpa using h⟩
