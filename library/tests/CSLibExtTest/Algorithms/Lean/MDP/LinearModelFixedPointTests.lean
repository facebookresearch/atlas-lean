/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.LinearModelFixedPoint
import Mathlib.Tactic

/-!
# Tests for linear models and Bellman error features

Two states and `γ = 1/2` throughout.

* From either state the chain moves to the second state, the weights are `(1/2, 1/2)`, the
  feature is `(1, 2)` and the reward `(1, 0)`. The linear model is `r_Φ = 1/5`, `P_Φ = 6/5`, the
  only temporal-difference solution is `w = 1/2`, the model errors are
  `Δ_R = Δ_Φ = (4/5, -2/5)`, and the Bellman residual is `Δ_R + γ Δ_Φ w = (1, -1/2)`.
* The constant feature spans an invariant subspace containing the reward `(1, 1)`: every
  temporal-difference solution is the value `(2, 2)`.
* The chain that swaps the states, with uniform weights and reward `(1, 0)`, has value
  `(4/3, 2/3)`. The Bellman error of `(1, 1)` is `(1/2, -1/2)`, and adding it to the constant
  feature makes the approximation exact.
-/

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Matrix Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.LinearModelFixedPointTests

private theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

/-- From either state, move to the second state. -/
noncomputable def toSecond : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]

theorem toSecond_mem : toSecond ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> try fin_cases j
  all_goals simp [toSecond, Fin.sum_univ_two]

theorem toSecond_mulVec (v : Fin 2 → ℝ) : toSecond *ᵥ v = ![v 1, v 1] := by
  ext s
  fin_cases s <;> simp [toSecond, mulVec, dotProduct, Fin.sum_univ_two]

/-- The uniform weights. -/
noncomputable def unif : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem unif_pos (s : Fin 2) : 0 < unif s := by fin_cases s <;> norm_num [unif]

/-! ### One feature -/

/-- The feature `(1, 2)`. -/
noncomputable def feat : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]

/-- The fitted next-feature matrix `6/5`. -/
noncomputable def featModel : Matrix (Fin 1) (Fin 1) ℝ := !![6 / 5]

theorem feat_mulVec (w : Fin 1 → ℝ) : feat *ᵥ w = ![w 0, 2 * w 0] := by
  ext s
  fin_cases s <;> simp [feat, mulVec, dotProduct]

theorem feat_gram (x : Fin 2 → ℝ) : (featᵀ * diagonal unif) *ᵥ x = ![(x 0 + 2 * x 1) / 2] := by
  ext j
  fin_cases j
  simp [feat, unif, mulVec, dotProduct, Fin.sum_univ_two, mul_diagonal]
  ring

theorem feat_hr : (featᵀ * diagonal unif) *ᵥ (![1, 0] - feat *ᵥ ![1 / 5]) = 0 := by
  rw [feat_gram, feat_mulVec]
  ext j
  fin_cases j
  norm_num

theorem feat_error : toSecond * feat - feat * featModel = !![4 / 5; -2 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [feat, featModel, toSecond] <;> norm_num

theorem feat_hM : featᵀ * diagonal unif * (toSecond * feat - feat * featModel) = 0 := by
  rw [feat_error]
  ext i j
  fin_cases i; fin_cases j
  simp [feat, unif, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

-- The temporal-difference solution, the model errors and the split of the Bellman residual.
example :
    (∀ w : Fin 1 → ℝ, (featᵀ * diagonal unif) *ᵥ
        (![1, 0] + (1 / 2 : ℝ) • (toSecond *ᵥ (feat *ᵥ w)) - feat *ᵥ w) = 0 ↔ w = ![1 / 2]) ∧
    ![1, 0] - feat *ᵥ ![1 / 5] = ![4 / 5, -2 / 5] ∧
    toSecond * feat - feat * featModel = !![4 / 5; -2 / 5] ∧
    ![1, 0] + (1 / 2 : ℝ) • (toSecond *ᵥ (feat *ᵥ ![1 / 2])) - feat *ᵥ ![1 / 2] = ![1, -1 / 2] ∧
    ![1, 0] + (1 / 2 : ℝ) • (toSecond *ᵥ (feat *ᵥ ![1 / 2])) - feat *ᵥ ![1 / 2] =
      (![1, 0] - feat *ᵥ ![1 / 5]) +
        (1 / 2 : ℝ) • ((toSecond * feat - feat * featModel) *ᵥ ![1 / 2]) := by
  obtain ⟨-, h2, h3, -⟩ := tdSolution_linearModel feat unif_pos toSecond ![1, 0] (1 / 2)
    feat_hr feat_hM
  have hinj : ∀ u : Fin 1 → ℝ, feat *ᵥ u = 0 → u = 0 := fun u hu => by
    have := congrFun hu 0
    rw [feat_mulVec] at this
    ext i
    fin_cases i
    simpa using this
  obtain ⟨-, -, -, h3⟩ := h3 hinj
  have hmodel : ∀ w : Fin 1 → ℝ,
      ![1 / 5] + (1 / 2 : ℝ) • (featModel *ᵥ w) = ![1 / 5 + 3 / 5 * w 0] :=
    fun w => by
      ext i
      fin_cases i
      simp [featModel, dotProduct]
      ring
  have hsol : ∀ w : Fin 1 → ℝ, w = ![1 / 5] + (1 / 2 : ℝ) • (featModel *ᵥ w) ↔ w = ![1 / 2] :=
    fun w => by
      rw [hmodel]
      constructor
      · intro h
        have h0 := congrFun h 0
        simp at h0
        ext i
        fin_cases i
        simp
        linarith
      · rintro rfl
        ext i
        fin_cases i
        simp
        norm_num
  have htd : (featᵀ * diagonal unif) *ᵥ (![1, 0] + (1 / 2 : ℝ) • (toSecond *ᵥ
      (feat *ᵥ ![1 / 2])) - feat *ᵥ ![1 / 2]) = 0 := by
    rw [h3, hsol]
  refine ⟨fun w => by rw [h3, hsol], ?_, feat_error, ?_, h2 _ htd⟩
  · rw [feat_mulVec]
    ext s
    fin_cases s <;> simp <;> norm_num
  · rw [feat_mulVec, toSecond_mulVec]
    ext s
    fin_cases s <;> norm_num

/-! ### An invariant feature -/

/-- The constant feature. -/
noncomputable def ones : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

/-- The `1 × 1` identity matrix, written as a matrix literal. -/
noncomputable def oneModel : Matrix (Fin 1) (Fin 1) ℝ := !![1]

theorem ones_mulVec (w : Fin 1 → ℝ) : ones *ᵥ w = ![w 0, w 0] := by
  ext s
  fin_cases s <;> simp [ones, mulVec, dotProduct]

-- The constant feature spans an invariant subspace containing the reward `(1, 1)`, so every
-- temporal-difference solution is the value `(2, 2)`.
example :
    (∃ w : Fin 1 → ℝ, (onesᵀ * diagonal unif) *ᵥ
        (![1, 1] + (1 / 2 : ℝ) • (toSecond *ᵥ (ones *ᵥ w)) - ones *ᵥ w) = 0) ∧
    ∀ w : Fin 1 → ℝ, (onesᵀ * diagonal unif) *ᵥ
        (![1, 1] + (1 / 2 : ℝ) • (toSecond *ᵥ (ones *ᵥ w)) - ones *ᵥ w) = 0 → w = ![2] := by
  have hR : (![1, 1] : Fin 2 → ℝ) = ones *ᵥ ![1] := by
    rw [ones_mulVec]
    rfl
  have hP : toSecond * ones = ones * oneModel := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ones, oneModel, toSecond, Matrix.mul_apply, Fin.sum_univ_two]
  have hr : (onesᵀ * diagonal unif) *ᵥ (![1, 1] - ones *ᵥ ![1]) = 0 := by
    rw [← hR, sub_self, mulVec_zero]
  have hM : onesᵀ * diagonal unif * (toSecond * ones - ones * oneModel) = 0 := by
    rw [hP, sub_self, Matrix.mul_zero]
  have hV : mrpValue toSecond toSecond_mem half_nonneg half_lt_one ![1, 1] = ![2, 2] :=
    (eq_mrpValue toSecond_mem half_nonneg half_lt_one fun s => by
      fin_cases s <;> simp [toSecond, Fin.sum_univ_two] <;> norm_num).symm
  obtain ⟨-, -, -, h4⟩ := tdSolution_linearModel ones unif_pos toSecond ![1, 1] (1 / 2) hr hM
  obtain ⟨hex, hval⟩ := h4 toSecond_mem half_nonneg half_lt_one ⟨_, hR⟩ ⟨_, hP⟩
  refine ⟨hex, fun w hw => ?_⟩
  have h := congrFun ((hval w hw).trans hV) 0
  rw [ones_mulVec] at h
  ext i
  fin_cases i
  simpa using h

/-! ### A Bellman error feature -/

/-- The chain that swaps the two states. -/
noncomputable def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swap_mem : swap ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> try fin_cases j
  all_goals simp [swap, Fin.sum_univ_two]

theorem swap_mulVec (v : Fin 2 → ℝ) : swap *ᵥ v = ![v 1, v 0] := by
  ext s
  fin_cases s <;> simp [swap, mulVec, dotProduct, Fin.sum_univ_two]

theorem swap_value :
    mrpValue swap swap_mem half_nonneg half_lt_one ![1, 0] = ![4 / 3, 2 / 3] :=
  (eq_mrpValue swap_mem half_nonneg half_lt_one fun s => by
    fin_cases s <;> norm_num [swap, Fin.sum_univ_two]).symm

-- The swap chain preserves the uniform weighted norm, the Bellman error of `(1, 1)` is
-- `(1/2, -1/2)`, and the value lies in the span of `(1, 1)` and that Bellman error.
example :
    (∀ v : Fin 2 → ℝ, ∑ s, unif s * (swap *ᵥ v) s ^ 2 ≤ ∑ s, unif s * v s ^ 2) ∧
    (![1, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (swap *ᵥ ![1, 1]) - ![1, 1] = ![1 / 2, -1 / 2] ∧
    mrpValue swap swap_mem half_nonneg half_lt_one ![1, 0] ∈
      Submodule.span ℝ {![1, 1], ![1 / 2, -1 / 2]} := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [swap_mulVec]
    simp [unif, Fin.sum_univ_two]
    linarith
  · rw [swap_mulVec]
    ext s
    fin_cases s <;> norm_num
  · rw [swap_value]
    have e : (![4 / 3, 2 / 3] : Fin 2 → ℝ) =
        (1 : ℝ) • ![1, 1] + (2 / 3 : ℝ) • ![1 / 2, -1 / 2] := by
      ext s
      fin_cases s <;> simp <;> norm_num
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end CSLibExtTest.Algorithms.Lean.MDP.LinearModelFixedPointTests
