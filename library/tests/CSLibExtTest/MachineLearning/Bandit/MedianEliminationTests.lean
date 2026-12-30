/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.MedianElimination
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Median elimination tests

* One arm: there is no round, no sample is drawn, and the output is the arm.
* Two deterministic arms with means `1/5` and `9/10`, `ε = 1/2` and `δ = 1/2`: the one round
  draws `n₀ = ⌈128 log 12⌉ > 0` samples of each arm and keeps the arm of mean `9/10`. The
  hypotheses of the theorem hold on a one-point probability space, and its bound applies.
* Four arms, `ε = 1` and `δ = 3/4`: there are two rounds, with `4` and then `2` arms,
  `n₀ = ⌈96 log 2⌉ = 67` and `n₁ = ⌈(2048/9) log 2⌉ = 158` samples of each arm, so
  `4 · 67 + 2 · 158 = 584` samples in all, below the bound `8 + 12672 log 2` of the theorem.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.MedianElimination

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit

/-! ### One arm -/

-- With one arm the output is the arm itself and no sample is drawn.
example (ε δ : ℝ) (x : ℕ → Fin 1 → ℕ → ℝ) :
    Nat.log 2 (Fintype.card (Fin 1)) = 0 ∧
      medianElimination ε δ x (Nat.log 2 (Fintype.card (Fin 1))) = {0} := by
  refine ⟨by simp, ?_⟩
  simp [medianElimination]

/-! ### Two deterministic arms -/

/-- The means of the two arms. -/
noncomputable def mean2 : Fin 2 → ℝ := ![1 / 5, 9 / 10]

/-- Every sample of an arm equals its mean. -/
noncomputable def table2 : ℕ → Fin 2 → ℕ → ℝ := fun _ a _ ↦ mean2 a

-- The first round draws a positive number of samples of each arm.
theorem samples2_pos :
    0 < ⌈2 / ((1 / 2 : ℝ) / 4 * (3 / 4) ^ 0) ^ 2 * Real.log (3 / ((1 / 2) / 2 ^ (0 + 1)))⌉₊ := by
  refine Nat.ceil_pos.2 (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

-- The round keeps the arm of mean `9/10`.
theorem medianElimination_table2 : medianElimination (1 / 2) (1 / 2) table2 1 = {1} := by
  have hn : (⌈2 / ((1 / 2 : ℝ) / 4 * (3 / 4) ^ 0) ^ 2 *
      Real.log (3 / ((1 / 2) / 2 ^ (0 + 1)))⌉₊ : ℝ) ≠ 0 := by
    exact_mod_cast samples2_pos.ne'
  have h0 : medianElimination (1 / 2) (1 / 2) table2 0 = univ := rfl
  change (if 2 ≤ (medianElimination (1 / 2) (1 / 2) table2 0).card then _ else _) = _
  simp only [h0, card_univ, Fintype.card_fin, le_refl, ↓reduceIte]
  simp only [table2, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
  ext a
  fin_cases a <;> norm_num [mean2]

-- On a one-point probability space every family of real random variables is independent.
theorem iIndepFun_dirac_unit {ι : Type*} (f : ι → Unit → ℝ) :
    iIndepFun f (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, f i () ∈ sets i
  · have hmem : () ∈ ⋂ i ∈ S, f i ⁻¹' sets i := by simpa using h
    rw [Measure.dirac_apply_of_mem hmem]
    exact (prod_eq_one fun i hi ↦
      Measure.dirac_apply_of_mem (show () ∈ f i ⁻¹' sets i from h i hi)).symm
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    have h0 : Measure.dirac () (f i ⁻¹' sets i) = 0 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
      simp [hni]
    have h0' : Measure.dirac () (⋂ i ∈ S, f i ⁻¹' sets i) = 0 :=
      measure_mono_null (Set.biInter_subset_of_mem hi) h0
    rw [h0', prod_eq_zero hi h0]

-- The theorem applies to the deterministic arms: the output is within `1/2` of the best mean
-- with probability at least `1/2`.
example : 1 - 1 / 2 ≤ (Measure.dirac ()).real {ω : Unit | ∀ a ∈ medianElimination (1 / 2)
    (1 / 2) (fun ℓ b i ↦ (fun _ a _ _ ↦ mean2 a : ℕ → Fin 2 → ℕ → Unit → ℝ) ℓ b i ω)
    (Nat.log 2 (Fintype.card (Fin 2))), ∀ b, mean2 b - 1 / 2 ≤ mean2 a} :=
  (medianElimination_pac (by norm_num) (by norm_num) (fun _ a _ _ ↦ mean2 a)
    (fun _ _ _ ↦ measurable_const) (iIndepFun_dirac_unit _) (fun _ a _ ↦ by
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      fin_cases a <;> norm_num [mean2])
    mean2 (fun _ _ _ ↦ by simp)).2.2.1

/-! ### Four arms -/

-- With four arms there are two rounds, with `4` and `2` arms, and the last set is one arm.
example (x : ℕ → Fin 4 → ℕ → ℝ) :
    Nat.log 2 (Fintype.card (Fin 4)) = 2 ∧ (medianElimination 1 (3 / 4) x 0).card = 4 ∧
      (medianElimination 1 (3 / 4) x 1).card = 2 ∧
      (medianElimination 1 (3 / 4) x 2).card = 1 := by
  have hL : Nat.log 2 (Fintype.card (Fin 4)) = 2 := by
    simp only [Fintype.card_fin]
    rw [show 4 = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
  have hc := (medianElimination_pac (α := Fin 4) (ε := 1) (δ := 3 / 4) (by norm_num) (by norm_num)
    (P := Measure.dirac ()) (fun _ _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ measurable_const)
    (iIndepFun_dirac_unit _) (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by norm_num)
    (fun _ ↦ 0) (fun _ _ _ ↦ by simp)).1 x
  refine ⟨hL, ?_, ?_, ?_⟩
  · simpa using hc 0 (by omega)
  · simpa using hc 1 (by omega)
  · simpa using hc 2 (by omega)

-- The number of samples of each arm in the first round is `⌈96 log 2⌉ = 67`.
theorem samples4_zero :
    ⌈2 / ((1 : ℝ) / 4 * (3 / 4) ^ 0) ^ 2 * Real.log (3 / ((3 / 4) / 2 ^ (0 + 1)))⌉₊ = 67 := by
  have h : 2 / ((1 : ℝ) / 4 * (3 / 4) ^ 0) ^ 2 * Real.log (3 / ((3 / 4) / 2 ^ (0 + 1))) =
      96 * Real.log 2 := by
    rw [show (3 : ℝ) / ((3 / 4) / 2 ^ (0 + 1)) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    ring
  rw [h, Nat.ceil_eq_iff (by norm_num)]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

-- The number of samples of each arm in the second round is `⌈(2048/9) log 2⌉ = 158`.
theorem samples4_one :
    ⌈2 / ((1 : ℝ) / 4 * (3 / 4) ^ 1) ^ 2 * Real.log (3 / ((3 / 4) / 2 ^ (1 + 1)))⌉₊ = 158 := by
  have h : 2 / ((1 : ℝ) / 4 * (3 / 4) ^ 1) ^ 2 * Real.log (3 / ((3 / 4) / 2 ^ (1 + 1))) =
      2048 / 9 * Real.log 2 := by
    rw [show (3 : ℝ) / ((3 / 4) / 2 ^ (1 + 1)) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
    ring
  rw [h, Nat.ceil_eq_iff (by norm_num)]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

-- With four arms, `ε = 1` and `δ = 3/4`, median elimination draws `584` samples, below the
-- bound `2 · 4 + (32 · 4) (9 log 8 + 72 log 2) = 8 + 12672 log 2` of the theorem.
example (x : ℕ → Fin 4 → ℕ → ℝ) :
    ∑ ℓ ∈ range (Nat.log 2 (Fintype.card (Fin 4))), (medianElimination 1 (3 / 4) x ℓ).card *
      ⌈2 / ((1 : ℝ) / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / ((3 / 4) / 2 ^ (ℓ + 1)))⌉₊ = 584 ∧
    (584 : ℝ) ≤ 2 * Fintype.card (Fin 4) + 32 * Fintype.card (Fin 4) / 1 ^ 2 *
      (9 * Real.log (6 / (3 / 4)) + 72 * Real.log 2) := by
  have hL : Nat.log 2 (Fintype.card (Fin 4)) = 2 := by
    simp only [Fintype.card_fin]
    rw [show 4 = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
  have hpac := medianElimination_pac (α := Fin 4) (ε := 1) (δ := 3 / 4) (by norm_num) (by norm_num)
    (P := Measure.dirac ()) (fun _ _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ measurable_const)
    (iIndepFun_dirac_unit _) (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by norm_num)
    (fun _ ↦ 0) (fun _ _ _ ↦ by simp)
  have hsum : ∑ ℓ ∈ range (Nat.log 2 (Fintype.card (Fin 4))),
      (medianElimination 1 (3 / 4) x ℓ).card *
      ⌈2 / ((1 : ℝ) / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / ((3 / 4) / 2 ^ (ℓ + 1)))⌉₊ = 584 := by
    rw [hL, sum_range_succ, sum_range_one, samples4_zero, samples4_one,
      hpac.1 x 0 (by rw [hL]; omega), hpac.1 x 1 (by rw [hL]; omega)]
    simp
  refine ⟨hsum, ?_⟩
  have h := hpac.2.2.2 (by norm_num) x
  rw [hsum] at h
  exact_mod_cast h

end CSLibExtTest.MachineLearning.Bandit.MedianElimination
