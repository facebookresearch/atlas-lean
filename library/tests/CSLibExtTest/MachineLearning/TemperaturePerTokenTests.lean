/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.TemperaturePerToken
import MathlibExt.Probability.FiniteProbability

/-!
# A low temperature at every token: tests

* The conventions: the exponent `0` gives the uniform law, the exponent `1` keeps the law, and a
  nonzero exponent keeps the points of probability `0`.
* One token: the token-level and the answer-level laws agree.
* The exponent `1`: both laws are the law of the answers.
* Independent tokens: the normalizers are constant and the two laws agree.
* The example with two second tokens and `λ = 2`: `4/13` against `8/17`, from `2/5`.
* Next-token laws with zeros: an impossible answer stays impossible under both laws.
-/

namespace CSLibExtTest.MachineLearning.TemperaturePerTokenTests

open Cslib.MachineLearning.TokenLevelKL Cslib.MachineLearning.TemperaturePerToken
  MathlibExt.Probability.FiniteProbability

variable {V : Type} [Fintype V]

/-! ### The conventions -/

-- The exponent `0` gives the uniform law.
example (μ : PMF V) (v : V) : (sharpen 0 μ v).toReal = 1 / Fintype.card V := by
  rw [sharpen, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (powerSum_pos _ _).le)]
  simp [powerSum]

-- The exponent `1` keeps the law.
example (μ : PMF V) : sharpen 1 μ = μ := by
  refine PMF.ext fun v => ?_
  rw [sharpen, PMF.ofFintype_apply, powerSum]
  simp only [Real.rpow_one, sum_toReal_eq_one, div_one,
    ENNReal.ofReal_toReal (PMF.apply_ne_top μ v)]

-- A nonzero exponent keeps the points of probability `0`.
example (lam : ℝ) (hlam : lam ≠ 0) (μ : PMF V) (v : V) (hv : μ v = 0) : sharpen lam μ v = 0 := by
  rw [sharpen, PMF.ofFintype_apply, hv, ENNReal.toReal_zero, Real.zero_rpow hlam, zero_div,
    ENNReal.ofReal_zero]

/-! ### One token -/

-- With one token, the two laws agree for every exponent.
example (lam : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V) :
    answerLaw lam π 1 = tokenLaw lam π 1 := by
  refine (answerLaw_and_tokenLaw lam π 1).2.1.2 fun o _ => ?_
  have hW : ∀ o' : Fin 1 → V, pathWeight lam π 1 o' = powerSum lam (π 0 fun i => i.elim0) := by
    intro o'
    rw [pathWeight, Fin.prod_univ_one]
    exact congrArg _ (congrArg _ (funext fun i => i.elim0))
  rw [hW, powerSum, powerSum, ← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [seqLaw_apply, Fin.prod_univ_one]
  exact congrArg (· ^ lam) (congrArg ENNReal.toReal (congrArg₂ _ (congrArg _
    (funext fun i => i.elim0)) rfl))

/-! ### The exponent `1` -/

-- With the exponent `1`, both normalizers are `1` and the two laws agree.
example (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) : answerLaw 1 π T = tokenLaw 1 π T := by
  refine (answerLaw_and_tokenLaw 1 π T).2.1.2 fun o _ => ?_
  simp only [pathWeight, powerSum, Real.rpow_one, sum_toReal_eq_one, Finset.prod_const_one]

/-! ### Independent tokens -/

-- When every next token is drawn from the same law, the two laws agree for every exponent.
example (lam : ℝ) (μ : PMF V) (T : ℕ) :
    answerLaw lam (fun _ _ => μ) T = tokenLaw lam (fun _ _ => μ) T := by
  refine (answerLaw_and_tokenLaw lam _ T).2.1.2 fun o _ => ?_
  rw [pathWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin, powerSum, powerSum]
  simp only [seqLaw_apply, ENNReal.toReal_prod]
  rw [Finset.sum_congr rfl fun o' _ => (Real.finsetProd_rpow _ _
    (fun t _ => ENNReal.toReal_nonneg) lam).symm]
  rw [← Fintype.prod_sum (fun (_ : Fin T) v => (μ v).toReal ^ lam), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-! ### The example -/

-- With two second tokens and the exponent `2`: `4/13` against `8/17`, from `2/5`.
example : (tokenLaw 2 (examplePolicy 0) 2 ![1, 0]).toReal = 4 / 13 ∧
    (answerLaw 2 (examplePolicy 0) 2 ![1, 0]).toReal = 8 / 17 ∧
    (seqLaw (examplePolicy 0) 2 ![1, 0]).toReal = 2 / 5 := by
  obtain ⟨-, h0, h, -⟩ := tokenLaw_examplePolicy 0
  obtain ⟨h1, h2⟩ := h 2 two_pos
  refine ⟨?_, ?_, h0⟩
  · rw [h1]
    norm_num
  · rw [h2, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    norm_num

/-! ### Laws with zeros -/

-- In the example, the answer that starts with `B` and continues with `B` is impossible, and it
-- stays impossible under both laws for every positive exponent.
example (n : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    seqLaw (examplePolicy n) 2 ![1, 1] = 0 ∧ answerLaw lam (examplePolicy n) 2 ![1, 1] = 0 ∧
      tokenLaw lam (examplePolicy n) 2 ![1, 1] = 0 := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  have hp : seqLaw (examplePolicy n) 2 ![1, 1] = 0 := by
    rw [seqLaw_apply, Fin.prod_univ_two]
    change _ * (if (1 : Fin (n + 2)) = 0 then PMF.uniformFintype (Fin (n + 2))
      else PMF.pure 0) 1 = 0
    rw [ite_eq_right h10, PMF.pure_apply, ite_eq_right h10, mul_zero]
  have ha : answerLaw lam (examplePolicy n) 2 ![1, 1] = 0 := by
    rw [answerLaw, sharpen, PMF.ofFintype_apply, hp, ENNReal.toReal_zero,
      Real.zero_rpow hlam.ne', zero_div, ENNReal.ofReal_zero]
  refine ⟨hp, ha, ?_⟩
  have h := (answerLaw_and_tokenLaw lam (examplePolicy n) 2).1 ![1, 1]
  rw [ha, ENNReal.toReal_zero, zero_mul] at h
  have hW : 0 < pathWeight lam (examplePolicy n) 2 ![1, 1] :=
    Finset.prod_pos fun t _ => powerSum_pos _ _
  have hq := (mul_eq_zero.1 h.symm).resolve_right hW.ne'
  exact (ENNReal.toReal_eq_zero_iff _).1 hq |>.resolve_right (PMF.apply_ne_top _ _)

end CSLibExtTest.MachineLearning.TemperaturePerTokenTests
