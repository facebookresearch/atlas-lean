/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GreedyDecoding
import Mathlib.Tactic

/-!
# Greedy decoding: tests

* Two tokens and three steps: a greedy answer of probability `1/8` against an answer of
  probability `1/2`, the factor `2^2 = 4` of the bound.
* Two tokens, four steps and the policy that gives `true` the probability `3/4` at every step:
  since `(3/4)^4 = 81/256 ≥ 1/4`, the answer made of `true` only is a most likely one.
-/

namespace CSLibExtTest.MachineLearning.GreedyDecodingTests

open scoped ENNReal
open Cslib.MachineLearning.TokenLevelKL Cslib.MachineLearning.GreedyDecoding

/-! ### The factor is attained -/

example : ∃ (π : (t : ℕ) → (Fin t → Bool) → PMF Bool) (g y : Fin 3 → Bool), IsGreedy π g ∧
    seqLaw π 3 y = 2⁻¹ ∧ seqLaw π 3 g = 8⁻¹ := by
  obtain ⟨π, g, y, hg, hy, hyg⟩ := (exists_seqLaw_eq_pow_mul Bool (by simp) (T := 3)
    (by norm_num)).1
  refine ⟨π, g, y, hg, hy, ?_⟩
  rw [hy, Fintype.card_bool] at hyg
  have h4 : ((2 : ℕ) : ℝ≥0∞) ^ (3 - 1) = 4 := by norm_num
  rw [h4] at hyg
  have h : seqLaw π 3 g = 2⁻¹ / 4 := (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2 hyg.symm
  rw [h, div_eq_mul_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

/-! ### A condition under which the greedy answer is most likely -/

-- The law that gives `true` the probability `3/4` and `false` the probability `1/4`.
private noncomputable def threeQuarters : PMF Bool :=
  PMF.ofFintype (fun x ↦ if x then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

example (y : Fin 4 → Bool) :
    seqLaw (fun _ _ ↦ threeQuarters) 4 y ≤ seqLaw (fun _ _ ↦ threeQuarters) 4 (fun _ ↦ true) := by
  have hstep : ∀ t, ENNReal.ofReal (3 / 4) ≤
      stepProb (fun _ _ ↦ threeQuarters) (fun _ : Fin 4 ↦ true) t := fun t ↦ by
    simp [stepProb, threeQuarters, PMF.ofFintype_apply]
  have hm : 1 - ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (3 / 4) ^ 4 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h := isGreedy_and_seqLaw_le (fun _ _ ↦ threeQuarters) (fun _ : Fin 4 ↦ true)
  exact (h.1 (h.2 _ hstep hm)).2 y

end CSLibExtTest.MachineLearning.GreedyDecodingTests
