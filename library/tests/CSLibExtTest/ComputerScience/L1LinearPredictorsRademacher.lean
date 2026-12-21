/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.L1LinearPredictorsRademacher

/-!
# Tests for Rademacher complexity of l1-bounded linear predictors

Concrete non-degenerate instance with two features and three samples exercising
`Cslib.MachineLearning.Rademacher.rademacherComplexity_l1LinearPredictors_le`.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014.
-/

namespace CSLibExtTest.ComputerScience.L1LinearPredictorsRademacher

open scoped BigOperators

def testφ : Fin 2 → Fin 2 → ℝ := fun z j => if z.val + j.val = 1 then 1 else -1

def testS : Fin 3 → Fin 2 := fun i => ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩

theorem test_coord_bound : ∀ i j, |testφ (testS i) j| ≤ 1 := by
  intro i j
  simp only [testφ, testS]
  by_cases h : (i.val % 2) + j.val = 1 <;> simp [h]

theorem test_l1_bound :
    Cslib.MachineLearning.Rademacher.rademacherComplexity
      {v : Fin 3 → ℝ | ∃ w : Fin 2 → ℝ, (∑ j, |w j|) ≤ 1 ∧
        v = fun i => ∑ j, w j * testφ (testS i) j} ≤
      1 * 1 * Real.sqrt (2 * Real.log (2 * ((2 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ)) :=
  Cslib.MachineLearning.Rademacher.rademacherComplexity_l1LinearPredictors_le
    testφ testS 1 1 (by norm_num) (by norm_num) (by norm_num) test_coord_bound

end CSLibExtTest.ComputerScience.L1LinearPredictorsRademacher
