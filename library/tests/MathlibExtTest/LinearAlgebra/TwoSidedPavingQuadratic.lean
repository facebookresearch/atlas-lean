/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TwoSidedPavingQuadratic

/-!
# Tests for two-sided paving

The same coloring must witness the norm bound for every block. Specialize at tolerance one half
without changing the dimension-independent constant or supplying a coloring.
-/

open scoped Matrix.Norms.L2Operator
open MathlibExt.Analysis.CStarAlgebra.KadisonSingerWanted (pavingProj)
open MathlibExt.LinearAlgebra.TwoSidedPavingQuadraticOWR13674Problem020Wanted

example : ∃ K : ℝ, ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    A.IsHermitian → (∀ i, A i i = 0) → ‖A‖ ≤ 1 →
      ∃ (r : ℕ) (c : Fin n → Fin r), (r : ℝ) ≤ K ∧
        ∀ j, ‖pavingProj n r c j * A * pavingProj n r c j‖ ≤ 1 / 2 := by
  obtain ⟨C, h⟩ := twoSidedPavingQuadratic_holds
  exact ⟨C / (1 / 2) ^ 2, h (1 / 2) (by norm_num) (by norm_num)⟩
