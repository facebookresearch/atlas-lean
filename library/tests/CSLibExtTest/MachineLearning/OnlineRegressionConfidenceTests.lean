/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineRegressionConfidence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the confidence bound of an online predictor

* The identity and the bound on two functions, on numbers; the factor `4` is attained.
* Fair-sign noise: the coordinates of the infinite product of the law giving mass `1/2` to `1`
  and to `-1`, with the filtration of the first coordinates. Every hypothesis is proved, with
  `σ = 1`.
  - The constant target `1` and the fixed prediction `0`: the bound reads
    `-(ε_1 + ⋯ + ε_n) ≤ n / 4 + 2 log(1/δ)` at all times, and the excess loss is at most `3n`
    almost surely, which gives the second item with a bound that holds only almost surely.
  - The constant target `1` and the running mean of the past observations as prediction.
  - The prediction equal to the target: the squared distance and the excess loss vanish.
* No noise, with `σ = 0` and the trivial filtration: the squared distance is at most twice the
  excess loss at all times.
-/

open MeasureTheory ProbabilityTheory Finset
open CSLibExt.MachineLearning.OnlineRegressionConfidence

namespace CSLibExtTest.MachineLearning.OnlineRegressionConfidence

/-! ### On numbers -/

-- Two rounds: predictions `1, 2`, targets `0, 0`, noises `1, -1`: `5 = 7 + 2 · (-1)`.
example : ∑ t : Fin 2, (![1, 2] t - ![0, 0] t : ℝ) ^ 2 = 5 ∧
    ∑ t : Fin 2, ((![1, 2] t - ![1, -1] t : ℝ) ^ 2 - (![0, 0] t - ![1, -1] t) ^ 2) = 7 ∧
    ∑ t : Fin 2, (![1, 2] t - ![0, 0] t : ℝ) * ![1, -1] t = -1 ∧
    ∑ t : Fin 2, (![1, 2] t - ![0, 0] t : ℝ) ^ 2 =
      ∑ t : Fin 2, ((![1, 2] t - ![1, -1] t : ℝ) ^ 2 - (![0, 0] t - ![1, -1] t) ^ 2) +
        2 * ∑ t : Fin 2, (![1, 2] t - ![0, 0] t : ℝ) * ![1, -1] t := by
  refine ⟨by simp [Fin.sum_univ_two]; norm_num, by simp [Fin.sum_univ_two]; norm_num,
    by simp [Fin.sum_univ_two]; norm_num, ?_⟩
  exact (sum_sq_sub_eq_excessLoss_add univ ![(1 : ℝ), 2] ![0, 0] ![1, -1] ![1, -1]
    (fun t ↦ by fin_cases t <;> simp)).1

-- The factor `4` is attained: the prediction `0` and the functions `1` and `-1`, at one point.
example : ∑ t ∈ range 1, ((fun _ ↦ (1 : ℝ)) t - (fun _ ↦ (-1 : ℝ)) t) ^ 2 = 4 * 1 ∧
    ∑ t ∈ range 1, ((fun _ ↦ (1 : ℝ)) t - (fun _ ↦ (-1 : ℝ)) t) ^ 2 ≤ 4 * 1 := by
  have h := (sum_sq_sub_eq_excessLoss_add (range 1) (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ by simp)).2 (fun _ ↦ 1) (fun _ ↦ -1) 1 (by simp) (by simp)
  exact ⟨by norm_num, h⟩

/-! ### Fair-sign noise -/

-- The probability `1/2`.
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

-- The law of a fair sign.
private noncomputable abbrev sign : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) half

-- Fair signs at every round, independent of each other.
private noncomputable abbrev P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ sign

-- The coordinates are strongly measurable.
private theorem sm (i : ℕ) : StronglyMeasurable fun ω : ℕ → ℝ ↦ ω i :=
  (measurable_pi_apply i).stronglyMeasurable

-- The information after round `t`: the first `t + 1` coordinates.
private noncomputable abbrev 𝓕 : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.natural (fun i ω ↦ ω i) sm

-- The coordinate `t` is known at time `t`.
private theorem measurable_coord {s t : ℕ} (hst : s ≤ t) :
    Measurable[𝓕 t] fun ω : ℕ → ℝ ↦ ω s :=
  ((Filtration.stronglyAdapted_natural sm s).measurable).mono (𝓕.mono hst) le_rfl

-- The coordinates are independent.
private theorem indep_coord : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) P :=
  iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id

-- The fair signs are conditionally `1`-sub-Gaussian.
private theorem hsg (t : ℕ) (l : ℝ) :
    Integrable (fun ω : ℕ → ℝ ↦ Real.exp (l * ω (t + 1))) P ∧
      P[fun ω ↦ Real.exp (l * ω (t + 1)) | 𝓕 t] ≤ᵐ[P] fun _ ↦ Real.exp (l ^ 2 * 1 ^ 2 / 2) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ sign) (t + 1)
  have hint : Integrable (fun ω : ℕ → ℝ ↦ Real.exp (l * ω (t + 1))) P :=
    hmp.integrable_comp_of_integrable (g := fun z ↦ Real.exp (l * z))
      (integrable_bernoulliMeasure 1 (-1) half _)
  refine ⟨hint, ?_⟩
  have hind := iIndepFun.indep_comap_natural_of_lt sm indep_coord (Nat.lt_succ_self t)
  have hfm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω (t + 1)) inferInstance]
      fun ω : ℕ → ℝ ↦ Real.exp (l * ω (t + 1)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp
      (comap_measurable fun ω : ℕ → ℝ ↦ ω (t + 1))).stronglyMeasurable
  have hce := condExp_indep_eq (sm (t + 1)).measurable.comap_le (𝓕.le t) hfm hind
  have hmean : ∫ ω, Real.exp (l * ω (t + 1)) ∂P = Real.cosh l := by
    have h : ∫ ω, Real.exp (l * ω (t + 1)) ∂P = ∫ z, Real.exp (l * z) ∂sign := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply _).aemeasurable
        (by fun_prop : Measurable fun z : ℝ ↦ Real.exp (l * z)).aestronglyMeasurable]
    rw [h, integral_bernoulliMeasure, Real.cosh_eq]
    have hh : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
    simp only [hh, smul_eq_mul, mul_neg, mul_one]
    ring
  filter_upwards [hce] with ω hω
  rw [hω, hmean, one_pow, mul_one]
  exact Real.cosh_le_exp_half_sq l

-- The noise of round `t` is the coordinate `t`; it is known after round `t`.
private theorem hε (t : ℕ) : Measurable[𝓕 (t + 1)] fun ω : ℕ → ℝ ↦ ω (t + 1) :=
  measurable_coord le_rfl

-- The fair signs are at most `1`, almost surely.
private theorem ae_le_one : ∀ᵐ ω ∂P, ∀ t, ω t ≤ 1 := by
  refine ae_all_iff.2 fun t ↦ ?_
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ sign) t
  rw [ae_iff]
  have h : {ω : ℕ → ℝ | ¬ ω t ≤ 1} = (fun ω : ℕ → ℝ ↦ ω t) ⁻¹' Set.Ioi 1 := by
    ext ω
    simp
  rw [h, ← Measure.map_apply (measurable_pi_apply t) measurableSet_Ioi, hmp.map_eq]
  exact bernoulliMeasure_apply_of_notMem_of_notMem half measurableSet_Ioi (by simp) (by norm_num)

-- The constant target `1`, the fixed prediction `0`: at all times,
-- `-(ε_1 + ⋯ + ε_n) ≤ n / 4 + 2 log(1/δ)` with probability at least `1 - δ`.
example {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ n : ℕ, -∑ t ∈ Icc 1 n, ω t ≤ n / 4 + 2 * Real.log (1 / δ)} := by
  have h := (sum_sq_sub_le_two_mul_excessLoss_add 𝓕 (σ := 1) hδ (p := fun _ _ ↦ 0)
    (m := fun _ _ ↦ 1) (ε := fun t ω ↦ ω t) (y := fun t ω ↦ 1 + ω t) (fun _ _ ↦ rfl)
    (fun _ ↦ measurable_const) hε hsg).1
  refine h.trans (measureReal_mono (fun ω hω n ↦ ?_))
  have := hω n
  simp only [zero_sub, even_two, Even.neg_pow, one_pow, sum_const, Nat.card_Icc,
    add_tsub_cancel_right, nsmul_eq_mul, mul_one] at this
  have hsum : ∑ t ∈ Icc 1 n, ((1 + ω t) ^ 2 - (1 - (1 + ω t)) ^ 2) =
      n + 2 * ∑ t ∈ Icc 1 n, ω t := by
    rw [sum_congr rfl fun t _ ↦ show (1 + ω t) ^ 2 - (1 - (1 + ω t)) ^ 2 = 1 + 2 * ω t by ring,
      sum_add_distrib, sum_const, Nat.card_Icc, ← mul_sum]
    simp
  rw [hsum] at this
  linarith

-- The same predictor: its excess loss `n + 2(ε_1 + ⋯ + ε_n)` is at most `3n` almost surely, and
-- the second item applies with `β_n = 3n`.
example {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ n : ℕ, ∑ t ∈ Icc 1 n, ((fun _ _ ↦ (0 : ℝ)) t ω - (fun _ _ ↦ 1) t ω) ^ 2 ≤
      2 * (3 * n) + 8 * 1 ^ 2 * Real.log (1 / δ)} := by
  refine (sum_sq_sub_le_two_mul_excessLoss_add 𝓕 (σ := 1) hδ (p := fun _ _ ↦ 0)
    (m := fun _ _ ↦ 1) (ε := fun t ω ↦ ω t) (y := fun t ω ↦ 1 + ω t) (fun _ _ ↦ rfl)
    (fun _ ↦ measurable_const) hε hsg).2 (fun n _ ↦ 3 * n) ?_
  filter_upwards [ae_le_one] with ω hω n
  have h : ∀ t ∈ Icc 1 n, ((0 : ℝ) - (1 + ω t)) ^ 2 - (1 - (1 + ω t)) ^ 2 ≤ 3 := fun t _ ↦ by
    nlinarith [hω t]
  calc ∑ t ∈ Icc 1 n, (((0 : ℝ) - (1 + ω t)) ^ 2 - (1 - (1 + ω t)) ^ 2)
      ≤ ∑ _t ∈ Icc 1 n, (3 : ℝ) := sum_le_sum h
    _ = 3 * n := by simp [mul_comm]

-- The running mean of the past observations: it is known before the round.
private noncomputable def runningMean (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (∑ s ∈ Icc 1 (t - 1), (1 + ω s)) / (t - 1 : ℕ)

private theorem measurable_runningMean (t : ℕ) :
    Measurable[𝓕 t] fun ω ↦ runningMean (t + 1) ω - 1 := by
  refine Measurable.sub_const (Measurable.div_const ?_ _) 1
  refine Finset.measurable_sum _ fun s hs ↦ measurable_const.add (measurable_coord ?_)
  have := (mem_Icc.1 hs).2
  omega

-- The constant target `1` and the running mean as prediction.
example {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ n, ∑ t ∈ Icc 1 n, (runningMean t ω - 1) ^ 2 ≤
      2 * ∑ t ∈ Icc 1 n, ((runningMean t ω - (1 + ω t)) ^ 2 - (1 - (1 + ω t)) ^ 2) +
        8 * 1 ^ 2 * Real.log (1 / δ)} :=
  (sum_sq_sub_le_two_mul_excessLoss_add 𝓕 (σ := 1) hδ (p := runningMean) (m := fun _ _ ↦ 1)
    (ε := fun t ω ↦ ω t) (y := fun t ω ↦ 1 + ω t) (fun _ _ ↦ rfl) measurable_runningMean hε
    hsg).1

-- The prediction equal to the target: the squared distance and the excess loss vanish, and the
-- second item applies with `β = 0`.
example {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ n, ∑ t ∈ Icc 1 n, ((fun _ _ ↦ (1 : ℝ)) t ω - (fun _ _ ↦ 1) t ω) ^ 2 ≤
      2 * (fun _ _ ↦ (0 : ℝ)) n ω + 8 * 1 ^ 2 * Real.log (1 / δ)} := by
  refine (sum_sq_sub_le_two_mul_excessLoss_add 𝓕 (σ := 1) hδ (p := fun _ _ ↦ 1)
    (m := fun _ _ ↦ 1) (ε := fun t ω ↦ ω t) (y := fun t ω ↦ 1 + ω t) (fun _ _ ↦ rfl)
    (fun _ ↦ by simp) hε hsg).2 (fun _ _ ↦ 0) ?_
  exact ae_of_all _ fun ω n ↦ by simp

/-! ### No noise -/

-- With `σ = 0`, no noise and the trivial filtration, the squared distance is at most twice the
-- excess loss: here the prediction `0` and the target `1` at every round.
example {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ n, ∑ t ∈ Icc 1 n, ((fun _ _ ↦ (0 : ℝ)) t ω - (fun _ _ ↦ 1) t ω) ^ 2 ≤
      2 * ∑ t ∈ Icc 1 n, (((fun _ _ ↦ (0 : ℝ)) t ω - (fun _ _ ↦ 1) t ω) ^ 2 -
        ((fun _ _ ↦ (1 : ℝ)) t ω - (fun _ _ ↦ 1) t ω) ^ 2) + 8 * 0 ^ 2 * Real.log (1 / δ)} := by
  refine (sum_sq_sub_le_two_mul_excessLoss_add (Filtration.const ℕ _ le_rfl) (σ := 0) hδ
    (p := fun _ _ ↦ 0) (m := fun _ _ ↦ 1) (ε := fun _ _ ↦ 0) (y := fun _ _ ↦ 1)
    (fun _ _ ↦ by simp) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun t l ↦ ⟨by simp, ?_⟩)).1
  simp only [mul_zero, Real.exp_zero]
  rw [condExp_const (Filtration.le _ t)]
  exact ae_of_all _ fun _ ↦ by simp
