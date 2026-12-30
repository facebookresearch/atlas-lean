/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AveragedLogits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for averaged logits

* Two models on three answers with the weights `1/2` and `1/2`: the first theorem holds, and its
  equality case holds for two models whose laws on the wrong answers are both uniform.
* Different mistakes with `ℓ = 2 log 2`: each model is right with probability `4/9`, and the
  averaged logits are right with probability `1/2`.
* Two right answers with `ε = 1/10` and `δ = 1/100`: each model is right with probability `9/10`,
  and the averaged logits are right with probability `√89 / (√89 + 5)`.

Every hypothesis is proved.
-/

@[expose] public section

namespace Cslib.MachineLearning.AveragedLogitsTests

open Finset Real Cslib.MachineLearning.AveragedLogits

-- The weights `1/2` and `1/2`.
private noncomputable def half : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

private lemma half_weights (i : Fin 2) : half.weights i = 1 / 2 :=
  Convexity.StdSimplex.ofWeights_weights _ _ _ i

/-! ### The first theorem -/

-- Two models with interchanged wrong-answer logits: the odds of the first answer under the averaged
-- logits are at least the geometric mean of the odds, and some model of positive weight is not
-- better.
example (ℓ : ℝ) :
    ∏ i, odds (softmax (![![0, 0, -ℓ], ![0, -ℓ, 0]] i)) 0 ^ half.weights i ≤
      odds (softmax (averageLogits half ![![0, 0, -ℓ], ![0, -ℓ, 0]])) 0 ∧
    ∃ i, half.weights i ≠ 0 ∧ softmax (![![0, 0, -ℓ], ![0, -ℓ, 0]] i) 0 ≤
      softmax (averageLogits half ![![0, 0, -ℓ], ![0, -ℓ, 0]]) 0 :=
  have h := averageLogits_odds half ![![0, 0, -ℓ], ![0, -ℓ, 0]] (0 : Fin 3) ⟨1, by decide⟩
  ⟨h.1, h.2.1⟩

-- Two models whose laws on the two wrong answers are both uniform: equality.
example : ∏ i, odds (softmax (![![1, 0, 0], ![3, 0, 0]] i)) 0 ^ half.weights i =
    odds (softmax (averageLogits half ![![1, 0, 0], ![3, 0, 0]])) 0 := by
  refine ((averageLogits_odds half ![![1, 0, 0], ![3, 0, 0]] (0 : Fin 3) ⟨1, by decide⟩).2.2).2
    fun i j _ _ y hy => ?_
  have hcond : ∀ k : Fin 2, softmax (![![1, 0, 0], ![3, 0, 0]] k) y /
      (1 - softmax (![![1, 0, 0], ![3, 0, 0]] k) 0) = 1 / 2 := by
    intro k
    have he := exp_pos (1 : ℝ)
    have he3 := exp_pos (3 : ℝ)
    fin_cases k <;> fin_cases y <;> simp at hy <;>
      simp [softmax, Fin.sum_univ_three] <;> field_simp <;> ring
  rw [hcond i, hcond j]

/-! ### Different mistakes -/

example : softmax ![0, 0, -(2 * log 2)] 0 = 4 / 9 ∧
    softmax (fun y => (![0, 0, -(2 * log 2)] y + ![0, -(2 * log 2), 0] y) / 2) 0 = 1 / 2 := by
  have h := different_mistakes_cancel (2 * log 2)
  have e1 : exp (-(2 * log 2)) = 1 / 4 := by
    rw [show -(2 * log 2) = log (1 / 4) by
      rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, log_inv, log_pow]; push_cast; ring,
      exp_log (by norm_num)]
  have e2 : exp (-(2 * log 2 / 2)) = 1 / 2 := by
    rw [show -(2 * log 2 / 2) = log (1 / 2) by rw [one_div, log_inv]; ring,
      exp_log (by norm_num)]
  rw [h.1, h.2.2.2.1, e1, e2]
  norm_num

/-! ### Two right answers -/

example :
    softmax (fun y => log (![1 - 1 / 10 - 1 / 100, 1 / 100, 1 / 10] y)) 0 +
        softmax (fun y => log (![1 - 1 / 10 - 1 / 100, 1 / 100, 1 / 10] y)) 1 = 9 / 10 ∧
    softmax (fun y => (log (![1 - 1 / 10 - 1 / 100, 1 / 100, 1 / 10] y) +
        log (![1 / 100, 1 - 1 / 10 - 1 / 100, 1 / 10] y)) / 2) 0 +
      softmax (fun y => (log (![1 - 1 / 10 - 1 / 100, 1 / 100, 1 / 10] y) +
        log (![1 / 100, 1 - 1 / 10 - 1 / 100, 1 / 10] y)) / 2) 1 = √89 / (√89 + 5) := by
  have h := two_right_answers (ε := 1 / 10) (δ := 1 / 100) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨h1, -, h3, -, -, h6, -⟩ := h
  refine ⟨by rw [h1]; norm_num at h3 ⊢, ?_⟩
  rw [h6]
  have e : √((1 : ℝ) / 100 * (1 - 1 / 10 - 1 / 100)) = √89 / 100 := by
    rw [show (1 : ℝ) / 100 * (1 - 1 / 10 - 1 / 100) = 89 / 100 ^ 2 by norm_num, sqrt_div',
      sqrt_sq (by norm_num)]
    norm_num
  rw [e]
  have : 0 < √(89 : ℝ) := sqrt_pos.2 (by norm_num)
  field_simp
  ring

end Cslib.MachineLearning.AveragedLogitsTests
