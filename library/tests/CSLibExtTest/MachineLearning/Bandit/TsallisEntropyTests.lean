/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TsallisEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Follow the regularized leader with the Tsallis entropy: tests

* The closed form of the probabilities with `η = 1`: `L = (0, 5/12)` gives `(16/25, 9/25)` with
  `λ = 5/4`, and `L = (0, 3/2, 0)` gives `(4/9, 1/9, 4/9)` with `λ = 3/2`.
* With `η = 2` and `L = (0, 5/24)` the probabilities are again `(16/25, 9/25)`, and they are not
  of the form `(c⁻², (c + 5/24)⁻²)` without the learning rate.
* Two arms, two rounds and `η = 1` on the table whose first round pays `19/24` on both arms and
  whose second round pays `1` on arm `0` and `0` on arm `1`: the policy draws the arms of the first
  round with probabilities `1/2`, then `(9/25, 16/25)` after arm `0` and `(16/25, 9/25)` after
  arm `1`; its regret is exactly `1/2`, below the bound `4 √2 - 2` of the theorem.
* For `k ≥ 2` arms and `n ≥ 1` rounds, `√(8 k n) ≤ √(2 n k log k)`, the tuned bound of Exp3,
  exactly when `k ≥ 55`; for `k = 3` the bound of Exp3 is the smaller one.
-/

namespace CSLibExtTest.MachineLearning.Bandit.TsallisEntropyTests

open Finset Cslib.MachineLearning.Bandit.Adversarial

-- The normalizing number is `c` when `c` satisfies its two conditions.
private theorem lam_eq {k : ℕ} [NeZero k] {η : ℝ} (hη : 0 < η) {L : Fin k → ℝ} {c : ℝ}
    (hc : ∀ a, 0 < L a + c) (h : ∑ a, 1 / (η * (L a + c)) ^ 2 = 1) : tsallisLam η L = c :=
  (((tsallisProb_spec hη L).1 c).1 ⟨hc, h⟩).symm

/-! ### The closed form -/

private theorem prob_left : tsallisProb 1 ![(5 : ℝ) / 12, 0] = ![9 / 25, 16 / 25] := by
  have h : tsallisLam 1 ![(5 : ℝ) / 12, 0] = 5 / 4 :=
    lam_eq one_pos (fun a ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
  funext a
  fin_cases a <;> simp [tsallisProb, h] <;> norm_num

private theorem prob_right : tsallisProb 1 ![(0 : ℝ), 5 / 12] = ![16 / 25, 9 / 25] := by
  have h : tsallisLam 1 ![(0 : ℝ), 5 / 12] = 5 / 4 :=
    lam_eq one_pos (fun a ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
  funext a
  fin_cases a <;> simp [tsallisProb, h] <;> norm_num

/-- With `η = 1`, `L = (0, 5/12)` gives the probabilities `(16/25, 9/25)`. -/
example : tsallisProb 1 ![(0 : ℝ), 5 / 12] = ![16 / 25, 9 / 25] := prob_right

/-- With `η = 1`, `L = (0, 3/2, 0)` gives the probabilities `(4/9, 1/9, 4/9)`, with `λ = 3/2`. -/
example : tsallisProb 1 ![(0 : ℝ), 3 / 2, 0] = ![4 / 9, 1 / 9, 4 / 9] := by
  have h : tsallisLam 1 ![(0 : ℝ), 3 / 2, 0] = 3 / 2 :=
    lam_eq one_pos (fun a ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
  funext a
  fin_cases a <;> simp [tsallisProb, h] <;> norm_num

/-- With `η = 2` and `L = (0, 5/24)` the probabilities are `(16/25, 9/25)`, and no number `c`
gives them as `(c⁻², (c + 5/24)⁻²)`, the form without the learning rate. -/
example : tsallisProb 2 ![(0 : ℝ), 5 / 24] = ![16 / 25, 9 / 25] ∧
    ∀ c : ℝ, ¬ (1 / (0 + c) ^ 2 = 16 / 25 ∧ 1 / (5 / 24 + c) ^ 2 = 9 / 25) := by
  refine ⟨?_, fun c ⟨h1, h2⟩ ↦ ?_⟩
  · have h : tsallisLam 2 ![(0 : ℝ), 5 / 24] = 5 / 8 :=
      lam_eq two_pos (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num)
    funext a
    fin_cases a <;> simp [tsallisProb, h] <;> norm_num
  · rw [zero_add] at h1
    have hc : c ≠ 0 := by rintro rfl; norm_num at h1
    have hc' : 5 / 24 + c ≠ 0 := by intro h; rw [h] at h2; norm_num at h2
    have e1 : c ^ 2 = 25 / 16 := by
      rw [div_eq_iff (pow_ne_zero 2 hc)] at h1
      linarith
    have e2 : (5 / 24 + c) ^ 2 = 25 / 9 := by
      rw [div_eq_iff (pow_ne_zero 2 hc')] at h2
      linarith
    have : c = 45 / 16 := by nlinarith
    rw [this] at e1
    norm_num at e1

/-! ### Two arms and two rounds -/

-- The reward table: both arms pay `19/24` in round `0`; arm `0` pays `1` and arm `1` pays `0` in
-- round `1`.
private noncomputable def xTab : Fin 2 → Fin 2 → ℝ := ![![19 / 24, 19 / 24], ![1, 0]]

private theorem expect_pure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (f : α → ℝ) : (PMF.pure a).expect f = f a := by
  rw [PMF.expect, PMF.toMeasure_pure, MeasureTheory.integral_dirac]

private theorem expect_one (t : ℕ) (h : Fin t → Fin 2 × ℝ) (f : Fin 2 → ℝ) :
    (tsallisInf 1 t h).expect f = ∑ a, tsallisProb 1 (tsallisEst 1 t h) a * f a := by
  rw [PMF.expect_eq_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [tsallisInf, one_pos, ↓reduceDIte, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal ((tsallisProb_spec one_pos _).2.1 a).le]

private theorem prob_zero : tsallisProb 1 (0 : Fin 2 → ℝ) = fun _ ↦ 1 / 2 := by
  have h : tsallisLam 1 (0 : Fin 2 → ℝ) = √2 :=
    lam_eq one_pos (fun a ↦ by simp) (by simp)
  funext a
  simp [tsallisProb, h]

private theorem est_zero (h : Fin 0 → Fin 2 × ℝ) : tsallisEst 1 0 h = 0 := rfl

private theorem est_one (b : Fin 0 → Fin 2) (j : Fin 2) :
    tsallisEst 1 1 (history (Fin.init xTab) (Fin.snoc b j)) =
      if j = 0 then ![5 / 12, 0] else ![0, 5 / 12] := by
  funext a
  simp only [tsallisEst, prob_zero, history_apply]
  fin_cases j <;> fin_cases a <;> simp [xTab, Fin.init, Fin.snoc] <;> norm_num

/-- On the two-round table, the policy with `η = 1` has regret exactly `1/2`. -/
theorem regret_xTab : regret (tsallisInf 1) xTab = 1 / 2 := by
  have hE : (actionLaw (tsallisInf 1) xTab).expect (fun a ↦ ∑ t, xTab t (a t)) = 31 / 24 := by
    rw [expect_actionLaw_succ, expect_actionLaw_succ, actionLaw_zero, expect_pure,
      expect_one, est_zero, prob_zero]
    simp only [Fin.sum_univ_two]
    rw [expect_one, expect_one, est_one, est_one]
    simp only [Fin.sum_univ_two, one_ne_zero, ↓reduceIte, prob_left, prob_right]
    simp [xTab, Fin.snoc]
    norm_num
  have hmax : univ.sup' univ_nonempty (fun i ↦ ∑ t, xTab t i) = 43 / 24 := by
    refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [xTab, Fin.sum_univ_two] <;> norm_num
    · calc (43 : ℝ) / 24 = ∑ t, xTab t 0 := by simp [xTab, Fin.sum_univ_two]; norm_num
        _ ≤ _ := le_sup' (fun i ↦ ∑ t, xTab t i) (mem_univ 0)
  rw [regret, hmax, hE]
  norm_num

/-- The bound of the theorem for this table, `(2 √2 - 2) + 2 √2 = 4 √2 - 2`, is above the regret
`1/2`. -/
example : regret (tsallisInf 1) xTab ≤ 4 * √2 - 2 := by
  have h := (regret_tsallisInf_le xTab).2.1 (fun t i ↦ by
    fin_cases t <;> fin_cases i <;> simp [xTab] <;> norm_num) 1 one_pos
  norm_num at h
  linarith

/-! ### Comparison with Exp3 -/

-- `54 < e⁴ < 55`.
private theorem exp_four : 54 < Real.exp 4 ∧ Real.exp 4 < 55 := by
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor
  · calc (54 : ℝ) < 2.7182818283 ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  · calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := pow_lt_pow_left₀ h2 (Real.exp_pos 1).le (by norm_num)
      _ < 55 := by norm_num

/-- For `k ≥ 2` arms and `n ≥ 1` rounds, the bound `√(8 k n)` is at most the tuned bound
`√(2 n k log k)` of Exp3 exactly when `k ≥ 55`. -/
theorem sqrt_le_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    √(8 * k * n) ≤ √(2 * n * k * Real.log k) ↔ 55 ≤ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  rw [Real.sqrt_le_sqrt_iff (by positivity)]
  have : (8 : ℝ) * k * n ≤ 2 * n * k * Real.log k ↔ 4 ≤ Real.log k := by
    constructor
    · intro h; nlinarith [mul_pos hk' hn']
    · intro h; nlinarith [mul_pos hk' hn']
  rw [this, Real.le_log_iff_exp_le hk']
  constructor
  · intro h
    by_contra h'
    have : (k : ℝ) ≤ 54 := by exact_mod_cast (by omega : k ≤ 54)
    linarith [exp_four.1]
  · intro h
    have : (55 : ℝ) ≤ k := by exact_mod_cast h
    linarith [exp_four.2]

/-- For `k = 3` arms and every `n ≥ 1`, the tuned bound of Exp3 is the smaller one. -/
example {n : ℕ} (hn : 1 ≤ n) : √(2 * n * (3 : ℕ) * Real.log (3 : ℕ)) < √(8 * (3 : ℕ) * n) :=
  lt_of_not_ge fun h ↦ by have := (sqrt_le_iff (by norm_num) hn).1 h; omega

end CSLibExtTest.MachineLearning.Bandit.TsallisEntropyTests
