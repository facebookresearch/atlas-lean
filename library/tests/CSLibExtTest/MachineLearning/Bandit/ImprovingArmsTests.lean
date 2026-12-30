/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ImprovingArms

/-!
# Tests for arms that improve with their plays

Two arms: arm `0` gives `j` at its `j`-th play and arm `1` always gives `2` (with the values `0` and
`2` at `0`). Every hypothesis of the theorems is proved.

* One arm only: the plan with two plays of each arm earns `3 + 4 = 7`, at most `10`, what four
  plays of arm `0` earn.
* Following the best last reward with `ε = 1/2`: `9/2` in ten plays, while arm `1` alone earns `9`.
* Playing both arms twice: `10 ≤ 2² · 7`.
* The linear arm with two arms and `m = 3`: the fraction `2/7`.
-/

open Finset Cslib.MachineLearning.Bandit.ImprovingArms
open scoped unitInterval

namespace CSLibExtTest.MachineLearning.Bandit.ImprovingArms

-- The two arms.
private noncomputable def A : Fin 2 → ℕ → ℝ := ![fun j ↦ j, fun _ ↦ 2]

-- Their rewards never decrease.
private theorem hA (i : Fin 2) : MonotoneOn (A i) (Set.Ici 1) := by
  fin_cases i
  · intro a _ b _ hab; simp [A, hab]
  · intro a _ b _ _; simp [A]

-- Their totals in two and four plays.
private theorem totals : total (A 0) 2 = 3 ∧ total (A 1) 2 = 4 ∧ total (A 0) 4 = 10 ∧
    total (A 1) 4 = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [total, A, sum_range_succ] <;> norm_num

-- The best total in four plays is `10`.
private theorem sup_four : (univ.sup' univ_nonempty fun i ↦ total (A i) 4) = 10 := by
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (le_sup'_of_le _ (mem_univ 0) totals.2.2.1.ge)
  fin_cases i
  · exact totals.2.2.1.le
  · simp only [Fin.mk_one, totals.2.2.2]; norm_num

-- Two plays of each arm earn at most what four plays of arm `0` earn.
example : total (A 0) 2 + total (A 1) 2 ≤ 10 := by
  have h := total_le_sup hA 4 ![2, 2] (by simp)
  simpa [Fin.sum_univ_two, sup_four] using h

-- The value `ε = 1/2` in `[0, 1]`.
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- Following the best last reward earns `9/2` in ten plays, arm `1` alone `9`.
example : followReward (stepArms half) 10 = 9 / 2 ∧ total (stepArms half 1) 10 = 9 := by
  obtain ⟨h1, h2⟩ := (followReward_stepArms half).2 10 (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h1]; simp [half]; norm_num
  · rw [h2]; norm_num

-- Playing both arms twice: `10 ≤ 2² · 7`.
example : (univ.sup' univ_nonempty fun i ↦ total (A i) (2 * 2)) ≤
    2 ^ 2 * (total (A 0) 2 + total (A 1) 2) := by
  have h := (sup_total_le_sq_mul_sum hA (fun i ↦ by fin_cases i <;> simp [A])
    (fun i j ↦ by fin_cases i <;> simp [A] <;> linarith) 2).1
  simpa [Fin.sum_univ_two] using h

-- The linear arm with two arms and `m = 3`: the fraction `2/7`.
example : (∑ i, total ((linearArms : Fin 2 → ℕ → ℝ) i) 3) /
    (univ.sup' univ_nonempty fun i ↦ total ((linearArms : Fin 2 → ℕ → ℝ) i) (2 * 3)) = 2 / 7 := by
  rw [(equal_linearArms (k := 2)).2.1 3 (by norm_num)]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.ImprovingArms
