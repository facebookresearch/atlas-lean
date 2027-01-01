/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TsallisBestOfBothWorlds
import Mathlib.Tactic

/-!
# Follow the regularized leader with the Tsallis entropy and the rates `1/(2 √t)`: tests

* The rates: `η_1 = 1/2` and `η_4 = 1/4`.
* With two arms, the first round is uniform (`λ = 2 √2`).
* After arm `0` with the reward `1 - 5 √2 / 12` in the first round, the estimates are
  `(5 √2 / 6, 0)`, and the second round, at the rate `1/(2 √2)`, draws the arms with the exact
  probabilities `(9/25, 16/25)` (`λ = 5 √2 / 2`).
* Two arms, any horizon `n` and the table whose arm `0` pays `1` and arm `1` pays `0` in every
  round: the regret is at most `36 (1 + log n)`; on every two-armed table it is at most `6 √(2 n)`.
* A random table with one round and two arms, drawn by a fair coin: the rewards are `(1, 0)` or
  `(1/2, 0)`, so arm `0` leads by `3/4` on average. The expected regret against arm `0` is exactly
  `3/8`, and the theorem for independent rows bounds it by `48`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.TsallisBestOfBothWorldsTests

open Finset Cslib.MachineLearning.Bandit.Adversarial

-- The normalizing number is `c` when `c` satisfies its two conditions: the sum
-- `∑_a (η (L a + c))⁻²` decreases strictly in `c` where all `L a + c` are positive.
private theorem lam_eq {k : ℕ} [NeZero k] {η : ℝ} (hη : 0 < η) {L : Fin k → ℝ} {c : ℝ}
    (hc : ∀ a, 0 < L a + c) (h : ∑ a, 1 / (η * (L a + c)) ^ 2 = 1) : anytimeLam η L = c := by
  have hex : ∃ c, (∀ a, 0 < L a + c) ∧ ∑ a, 1 / (η * (L a + c)) ^ 2 = 1 := ⟨c, hc, h⟩
  unfold anytimeLam tsallisLam
  split_ifs
  obtain ⟨hc', h'⟩ := hex.choose_spec
  set c' := hex.choose
  have hlt : ∀ u v : ℝ, (∀ a, 0 < L a + u) → u < v →
      ∑ a, 1 / (η * (L a + v)) ^ 2 < ∑ a, 1 / (η * (L a + u)) ^ 2 := fun u v hu huv ↦
    sum_lt_sum_of_nonempty univ_nonempty fun a _ ↦ by
      have h1 : 0 < η * (L a + u) := mul_pos hη (hu a)
      have h2 : η * (L a + u) < η * (L a + v) := by nlinarith [hu a]
      exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h2 h1.le two_ne_zero)
  rcases lt_trichotomy c' c with hlt' | heq | hgt
  · have := hlt _ _ hc' hlt'
    linarith
  · exact heq
  · have := hlt _ _ hc hgt
    linarith

/-! ### The rates -/

/-- The rate of the first round is `1/2`, that of the fourth round `1/4`. -/
example : anytimeRate 0 = 1 / 2 ∧ anytimeRate 3 = 1 / 4 := by
  refine ⟨by simp [anytimeRate], ?_⟩
  have : √((3 : ℕ) + 1 : ℝ) = 2 := by
    rw [show ((3 : ℕ) : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [anytimeRate, this]
  norm_num

/-! ### Two rounds with two arms -/

-- `√2² = 2`.
private theorem sqrt_two_sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- With two arms the first round is uniform. -/
theorem prob_first : anytimeProb (anytimeRate 0) (anytimeEst 0 (fun _ : Fin 0 ↦ (0, 0))) =
    fun _ : Fin 2 ↦ 1 / 2 := by
  have hr : anytimeRate 0 = 1 / 2 := by simp [anytimeRate]
  have hest : anytimeEst 0 (fun _ : Fin 0 ↦ ((0 : Fin 2), (0 : ℝ))) = 0 := rfl
  have hs := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  have hl : anytimeLam (1 / 2) (0 : Fin 2 → ℝ) = 2 * √2 :=
    lam_eq (by norm_num) (fun a ↦ by simp only [Pi.zero_apply, zero_add]; positivity) (by
      simp only [Pi.zero_apply, zero_add, Fin.sum_univ_two]
      field_simp
      rw [sqrt_two_sq]
      norm_num)
  rw [hr, hest]
  funext a
  simp only [anytimeProb, tsallisProb, hl, Pi.zero_apply, zero_add]
  field_simp
  rw [sqrt_two_sq]

/-- After arm `0` with the reward `1 - 5 √2 / 12` in the first round, the second round, at the
rate `1/(2 √2)`, draws the arms with the probabilities `(9/25, 16/25)`. -/
example : anytimeProb (anytimeRate 1)
    (anytimeEst 1 (fun _ : Fin 1 ↦ ((0 : Fin 2), 1 - 5 * √2 / 12))) = ![9 / 25, 16 / 25] := by
  have hs := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  have hr : anytimeRate 1 = 1 / (2 * √2) := by
    simp only [anytimeRate]
    norm_num
  have hest : anytimeEst 1 (fun _ : Fin 1 ↦ ((0 : Fin 2), 1 - 5 * √2 / 12)) =
      ![5 * √2 / 6, 0] := by
    funext a
    have h0 := congrFun prob_first
    simp only [anytimeEst] at h0 ⊢
    simp only [h0]
    fin_cases a
    · simp
      ring
    · simp
  have hl : anytimeLam (1 / (2 * √2)) ![5 * √2 / 6, 0] = 5 * √2 / 2 :=
    lam_eq (by positivity) (fun a ↦ by
      fin_cases a
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        positivity
      · simp) (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp
      ring)
  rw [hr, hest]
  funext a
  fin_cases a <;> simp only [anytimeProb, tsallisProb, hl] <;> simp <;> field_simp <;> norm_num

/-! ### Instances of the theorem -/

-- The table whose arm `0` pays `1` and arm `1` pays `0` in every round.
private def xLead (n : ℕ) : Fin n → Fin 2 → ℝ := fun _ ↦ ![1, 0]

/-- On the table whose arm `0` leads every round by `1`, the regret is at most `36 (1 + log n)`. -/
example (n : ℕ) : regret anytimeTsallisInf (xLead n) ≤ 36 * (1 + Real.log n) := by
  have h := (regret_anytimeTsallisInf_le (xLead n) (fun t i ↦ by
    fin_cases i <;> simp [xLead])).2.2 0 (fun _ ↦ 1) (fun _ _ ↦ one_pos) (fun t a ha ↦ by
      fin_cases a
      · exact absurd rfl ha
      · simp [xLead])
  have e : ∑ a ∈ univ.erase (0 : Fin 2), 1 / (fun _ ↦ (1 : ℝ)) a = 1 := by
    rw [sum_const, card_erase_of_mem (mem_univ _)]
    simp
  rw [e, mul_one] at h
  exact h

/-- On every two-armed table with rewards in `[0, 1]`, the regret is at most `6 √(2 n)`. -/
example (n : ℕ) (x : Fin n → Fin 2 → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    regret anytimeTsallisInf x ≤ 6 * √(2 * n) := by
  have := (regret_anytimeTsallisInf_le x hx).2.1
  simpa using this

/-! ### A random table -/

open MeasureTheory

-- A fair coin.
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

-- The fair coin is a probability measure.
private instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

-- The integral against the fair coin is the average of the two values.
private theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
    (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- The table: one round, with the rewards `(1, 0)` or `(1/2, 0)`.
private noncomputable def Xc : Bool → Fin 1 → Fin 2 → ℝ := fun ω _ ↦
  if ω then ![1, 0] else ![1 / 2, 0]

-- On a one-round table, the regret against arm `0` is half the difference of the two rewards.
private theorem regret_one (x : Fin 1 → Fin 2 → ℝ) :
    ∑ t, x t 0 - (actionLaw anytimeTsallisInf x).expect (fun A ↦ ∑ t, x t (A t)) =
      (x 0 0 - x 0 1) / 2 := by
  rw [expect_actionLaw_succ, actionLaw_zero]
  have h0 : ∀ (b : Fin 0 → Fin 2) (h : Fin 0 → Fin 2 × ℝ), (anytimeTsallisInf 0 h).expect
      (fun j ↦ ∑ t, x t ((Fin.snoc b j : Fin 1 → Fin 2) t)) = (x 0 0 + x 0 1) / 2 := by
    intro b h
    rw [PMF.expect_eq_sum, Fin.sum_univ_two]
    have hp : ∀ j, (anytimeTsallisInf 0 h j).toReal = 1 / 2 := fun j ↦ by
      have := congrFun prob_first j
      rw [anytimeTsallisInf, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by
        rw [show anytimeEst 0 h = anytimeEst 0 (fun _ : Fin 0 ↦ ((0 : Fin 2), (0 : ℝ))) from rfl,
          this]
        norm_num)]
      exact this
    simp only [hp, Fin.sum_univ_one]
    simp [Fin.snoc]
    ring
  have hpure : ∀ (b : Fin 0 → Fin 2) (g : (Fin 0 → Fin 2) → ℝ), (PMF.pure b).expect g = g b :=
    fun b g ↦ by rw [PMF.expect, PMF.toMeasure_pure, integral_dirac]
  rw [hpure, h0, Fin.sum_univ_one]
  ring

/-- On the random table drawn by the fair coin, the expected regret against arm `0` is `3/8`. -/
example : ∫ ω, (∑ t, Xc ω t 0 -
    (actionLaw anytimeTsallisInf (Xc ω)).expect fun A ↦ ∑ t, Xc ω t (A t)) ∂coin = 3 / 8 := by
  simp_rw [regret_one]
  rw [integral_coin]
  simp [Xc]
  norm_num

/-- The theorem for independent rows, with the margin `3/4` of arm `0`, bounds the expected regret
against arm `0` by `36 (1 + log 1) (4/3) = 48`. -/
example : ∫ ω, (∑ t, Xc ω t 0 -
    (actionLaw anytimeTsallisInf (Xc ω)).expect fun A ↦ ∑ t, Xc ω t (A t)) ∂coin ≤ 48 := by
  have hXm : ∀ t a, Measurable fun ω ↦ Xc ω t a := fun _ _ ↦ measurable_of_finite _
  have hX : ∀ ω t a, Xc ω t a ∈ Set.Icc (0 : ℝ) 1 := fun ω t a ↦ by
    fin_cases a <;> cases ω <;> norm_num [Xc]
  have h := (integral_regret_anytimeTsallisInf_le (μ := coin) Xc hXm hX 0 (fun _ ↦ 3 / 4)
    (fun _ _ ↦ by norm_num)).2 (ProbabilityTheory.iIndepFun.of_subsingleton) (fun t a ha ↦ by
      fin_cases a
      · exact absurd rfl ha
      · rw [integral_coin]
        simp [Xc]
        norm_num)
  have e : ∑ a ∈ Finset.univ.erase (0 : Fin 2), 1 / (fun _ ↦ (3 / 4 : ℝ)) a = 4 / 3 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [e] at h
  simp only [Nat.cast_one, Real.log_one, add_zero] at h
  linarith

end CSLibExtTest.MachineLearning.Bandit.TsallisBestOfBothWorldsTests
