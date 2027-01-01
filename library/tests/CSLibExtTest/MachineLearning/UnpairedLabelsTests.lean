/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.UnpairedLabels

/-!
# Tests for the loss on single labels

Three answers with reference probabilities `1/4, 1/4, 1/2`, labeled good with probabilities
`1, 5/8, 1/4`, and equal weights `a = b = 1`, so that the values are `1, 1/4, -1/2`.

* With `κ = 1` the trained policy is `(3/4, 1/4, 0)`, at the level `c = 4`, the only level.
* With `κ = 3` it is `(11/12, 1/12, 0)`, at the level `c = 20/3`.
* With `κ = 4` it is `(1, 0, 0)`: the second answer has a positive value but probability `0`.
* With labels that are never wrong, good for the first and the third answer, the trained policy
  is the reference given a good answer, `(1/3, 0, 2/3)`.

Every hypothesis of the statements is proved.
-/

open Finset Real Cslib.MachineLearning.UnpairedLabels

namespace CSLibExtTest.MachineLearning.UnpairedLabels

/-- The reference probabilities. -/
noncomputable def ref : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- The probabilities of a good label. -/
noncomputable def good : Fin 3 → ℝ := ![1, 5 / 8, 1 / 4]

/-- The reference probabilities are nonnegative. -/
theorem ref_nonneg (y : Fin 3) : 0 ≤ ref y := by
  fin_cases y <;> norm_num [ref]

/-- **The values are `1, 1/4, -1/2`.** -/
theorem values : labelValue good 1 1 = ![1, 1 / 4, -1 / 2] := by
  funext y
  fin_cases y <;> norm_num [labelValue, good]

/-- `√(1/4) = 1/2`. -/
theorem sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- `√4 = 2`. -/
theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- `√(-1) = 0`. -/
theorem sqrt_neg_one : √(-1 : ℝ) = 0 := sqrt_eq_zero'.2 (by norm_num)

/-- **With `κ = 1` the optimum at the level `4` is `(3/4, 1/4, 0)`.** -/
theorem optimum_one : unpairedOptimum ref (labelValue good 1 1) 1 4 = ![3 / 4, 1 / 4, 0] := by
  rw [values]
  funext y
  fin_cases y <;> simp [unpairedOptimum, ref, sqrt_four, sqrt_neg_one] <;> norm_num

/-- **With `κ = 1` the trained policy is `(3/4, 1/4, 0)`, the unique minimizer of the loss.** -/
theorem trained_one (p : Fin 3 → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    unpairedLoss ref good 1 1 1 ![3 / 4, 1 / 4, 0] ≤ unpairedLoss ref good 1 1 1 p ∧
      (unpairedLoss ref good 1 1 1 p ≤ unpairedLoss ref good 1 1 1 ![3 / 4, 1 / 4, 0] →
        p = ![3 / 4, 1 / 4, 0]) := by
  have hsum : ∑ y, unpairedOptimum ref (labelValue good 1 1) 1 4 y = 1 := by
    rw [optimum_one, Fin.sum_univ_three]
    norm_num
  have h := (unpairedOptimum_isMinOn ref_nonneg (by norm_num) (by norm_num) hsum).2 p hp0 hp1
  rw [optimum_one] at h
  exact ⟨h.1, h.2.2⟩

/-- **The level `4` is the only level for `κ = 1`.** -/
theorem level_one (c : ℝ) (hc : 0 < c)
    (hsum : ∑ y, unpairedOptimum ref (labelValue good 1 1) 1 c y = 1) : c = 4 := by
  have hsum4 : ∑ y, unpairedOptimum ref (labelValue good 1 1) 1 4 y = 1 := by
    rw [optimum_one, Fin.sum_univ_three]
    norm_num
  obtain ⟨c₀, -, huniq⟩ := existsUnique_level ref_nonneg (v := labelValue good 1 1)
    (by norm_num : (0 : ℝ) < 1) ⟨0, by norm_num [ref], by norm_num [labelValue, good]⟩
  rw [huniq c ⟨hc, hsum⟩, huniq 4 ⟨by norm_num, hsum4⟩]

/-- **With `κ = 3` the optimum at the level `20/3` is `(11/12, 1/12, 0)`, the trained policy.** -/
theorem optimum_three :
    unpairedOptimum ref (labelValue good 1 1) 3 (20 / 3) = ![11 / 12, 1 / 12, 0] ∧
      ∑ y, unpairedOptimum ref (labelValue good 1 1) 3 (20 / 3) y = 1 := by
  have h : unpairedOptimum ref (labelValue good 1 1) 3 (20 / 3) = ![11 / 12, 1 / 12, 0] := by
    rw [values]
    funext y
    fin_cases y <;> simp [unpairedOptimum, ref, sqrt_four, sqrt_neg_one] <;> norm_num
  refine ⟨h, ?_⟩
  rw [h, Fin.sum_univ_three]
  norm_num

/-- **With `κ = 4` only the best answer is kept.** The trained policy is `(1, 0, 0)`, the unique
minimizer of the loss, although the second answer has the positive value `1/4`. -/
theorem trained_four (p : Fin 3 → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    conditional ref {0} = ![1, 0, 0] ∧
      unpairedLoss ref good 1 1 4 (conditional ref {0}) ≤ unpairedLoss ref good 1 1 4 p ∧
      (unpairedLoss ref good 1 1 4 p ≤ unpairedLoss ref good 1 1 4 (conditional ref {0}) →
        p = conditional ref {0}) := by
  have hB : ∑ y ∈ ({0} : Finset (Fin 3)), ref y = 1 / 4 := by simp [ref]
  have h := conditional_unique_minimizer (q := good) (a := 1) (b := 1) ref_nonneg
    (by norm_num : (0 : ℝ) < 4) (B := {0}) (by rw [hB]; norm_num) (v₁ := 1) (v₂ := 1 / 4)
    (by norm_num) (fun y hy _ => by
      rw [mem_singleton] at hy
      subst hy
      norm_num [labelValue, good]) (fun y hy _ => by
      rw [mem_singleton] at hy
      fin_cases y
      · exact absurd rfl hy
      · norm_num [labelValue, good]
      · norm_num [labelValue, good]) (by rw [hB, sqrt_quarter, sqrt_one]; norm_num)
  refine ⟨?_, (h.2.2 p hp0 hp1).1, (h.2.2 p hp0 hp1).2⟩
  funext y
  fin_cases y <;> simp [conditional, ref]

/-- Labels that are never wrong: good for the first and the third answer. -/
noncomputable def exact : Fin 3 → ℝ := ![1, 0, 1]

/-- **Labels that are never wrong.** With the weights `1` and `2` and `κ = 1`, the trained policy
is the reference given a good answer, `(1/3, 0, 2/3)`, and it is the unique minimizer. -/
theorem trained_exact (p : Fin 3 → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    conditional ref (univ.filter fun y => exact y = 1) = ![1 / 3, 0, 2 / 3] ∧
      unpairedLoss ref exact 1 2 1 (conditional ref (univ.filter fun y => exact y = 1)) ≤
        unpairedLoss ref exact 1 2 1 p ∧
      (unpairedLoss ref exact 1 2 1 p ≤
          unpairedLoss ref exact 1 2 1 (conditional ref (univ.filter fun y => exact y = 1)) →
        p = conditional ref (univ.filter fun y => exact y = 1)) := by
  have hG : univ.filter (fun y => exact y = 1) = ({0, 2} : Finset (Fin 3)) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    fin_cases y <;> norm_num [exact]
  have hm : ∑ y ∈ univ.filter (fun y => exact y = 1), ref y = 3 / 4 := by
    rw [hG]
    simp [ref]
    norm_num
  have h := exact_labels (q := exact) (a := 1) (b := 2) (κ := 1) ref_nonneg (by norm_num)
    (by norm_num) (by norm_num) (fun y => by fin_cases y <;> norm_num [exact])
    (by rw [hm]; norm_num)
  refine ⟨?_, (h.2.2 p hp0 hp1).1, (h.2.2 p hp0 hp1).2⟩
  funext y
  rw [conditional, hm]
  fin_cases y <;> simp [hG, ref] <;> norm_num

/-- **The sigmoid reading.** For the uniform policy on the three answers and `κ = 1`, the shifted
sigmoid of the first answer is the logistic function of `log (1/3) - log (1/4)`, here `4/7`. -/
theorem sigmoid_reading :
    labelSigmoid ref 1 (fun _ => 1 / 3) 0 = sigmoid (log ((1 / 3) / (1 / 4)) - log 1) ∧
      labelSigmoid ref 1 (fun _ => 1 / 3) 0 = 4 / 7 := by
  refine ⟨?_, ?_⟩
  · have h := labelSigmoid_eq_sigmoid (π₀ := ref) (p := fun _ => (1 / 3 : ℝ)) (κ := 1) (y := 0)
      (by norm_num [ref]) (by norm_num) (by norm_num)
    rw [h]
    norm_num [ref]
  · norm_num [labelSigmoid, ref]

end CSLibExtTest.MachineLearning.UnpairedLabels
