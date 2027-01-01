/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LayeredFacilityCharges
import Mathlib.Tactic

open MathlibExt.GameTheory.LayeredFacilityCharges MathlibExt.GameTheory.ShapleyValue

example : shapleyFormula (intersectionGame (Finset.univ : Finset Bool)) true = 1 / 2 := by
  rw [shapleyFormula_intersectionGame (by simp)]; norm_num

/-- Two overlapping layers with different costs: the shared user pays half of each. -/
example :
    shapleyFormula (∑ k : Fin 2, (![2, 4] k : ℝ) •
      intersectionGame (![{0, 1}, {1, 2}] k : Finset (Fin 3))) 1 = 3 := by
  rw [layers _ _ (fun k ↦ by fin_cases k <;> simp)]
  simp [Fin.sum_univ_two]
  norm_num

example :
    shapleyFormula (∑ k : Fin 2, (![2, 4] k : ℝ) •
      intersectionGame (![{0, 1}, {1, 2}] k : Finset (Fin 3))) 0 = 1 := by
  rw [layers _ _ (fun k ↦ by fin_cases k <;> simp)]
  simp [Fin.sum_univ_two]
