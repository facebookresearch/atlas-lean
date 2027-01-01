/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.TwoStageStratifiedSampling
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Two-stage stratified sampling: tests

* For `K = 1` and `n = 27K = 27`, there are `9` pilot samples.
* With constant samples `c_i` in every stratum, the estimate is `Σ w_i c_i`, with no error.
* Independent fair coins in one stratum satisfy the hypotheses, and the theorem bounds the mean
  squared error of the estimate by `1/(4n) + 8 √(log n) / n^(4/3)`.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.TwoStageStratifiedSamplingTests

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit

-- For `K = 1` and `n = 27`, the pilot stage takes `27^(2/3) = 9` samples.
example : pilotSize 1 27 = 9 := by
  rw [pilotSize, show ((27 : ℕ) : ℝ) / (1 : ℕ) = 3 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

-- With constant samples the estimate is exact.
example {Ω : Type*} (K n : ℕ) (w c : Fin K → ℝ) (ω : Ω) :
    twoStageEstimate K n w (fun i _ _ ↦ c i) ω = ∑ i, w i * c i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by unfold secondStageAllocation; omega))]

/-- Fair coins: the samples `j` of the strata are `true` or `false` with probability `1/2`
each, all independent. -/
noncomputable def coinLaw (K : ℕ) : Measure (Fin K × ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

-- The law of the coins is a probability measure.
instance (K : ℕ) : IsProbabilityMeasure (coinLaw K) := by
  unfold coinLaw
  infer_instance

/-- The value `1` or `0` of the coin `j` of the stratum `i`. -/
noncomputable def coin (K : ℕ) (i : Fin K) (j : ℕ) (ω : Fin K × ℕ → Bool) : ℝ :=
  if ω (i, j) then 1 else 0

-- The mean of a function of one coin.
theorem integral_coin (K : ℕ) (i : Fin K) (j : ℕ) (g : ℝ → ℝ) :
    ∫ ω, g (coin K i j ω) ∂coinLaw K = 1 / 2 * g 1 + 1 / 2 * g 0 := by
  have h := Measure.infinitePi_map_eval
    (fun _ : Fin K × ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) (i, j)
  rw [show (fun ω ↦ g (coin K i j ω)) = (fun ω ↦ (fun b : Bool ↦ g (if b then 1 else 0))
    ((fun ω : Fin K × ℕ → Bool ↦ ω (i, j)) ω)) from rfl,
    ← integral_map (φ := fun ω : Fin K × ℕ → Bool ↦ ω (i, j)) (measurable_pi_apply _).aemeasurable
      (f := fun b : Bool ↦ g (if b then 1 else 0)) (measurable_of_countable _).aestronglyMeasurable,
    coinLaw, h, integral_bernoulliMeasure]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  norm_num

-- Fair coins in one stratum: mean squared error at most `1/(4n) + 8 √(log n) / n^(4/3)`.
example (n : ℕ) (hn : 27 ≤ n) :
    ∫ ω, (twoStageEstimate 1 n (fun _ ↦ 1) (coin 1) ω - 1 / 2) ^ 2 ∂coinLaw 1 ≤
      1 / (4 * n) + 8 * √(Real.log n) / (n : ℝ) ^ ((4 : ℝ) / 3) := by
  have hm : ∀ i j, Measurable (coin 1 i j) := fun i j ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i, j))
  have hind : iIndepFun (fun p : Fin 1 × ℕ ↦ coin 1 p.1 p.2) (coinLaw 1) :=
    iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
      fun _ ↦ measurable_of_countable _
  obtain ⟨-, -, h, -⟩ := twoStage_stratified_sampling (P := coinLaw 1) (by omega)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp) (coin 1) hm hind
    (fun i j ω ↦ by unfold coin; split_ifs <;> norm_num) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    (fun _ ↦ by norm_num) (fun i j ↦ by
      have := integral_coin 1 i j id
      simp only [id] at this
      rw [this]; norm_num)
    (fun i j ↦ by rw [integral_coin (g := fun x ↦ (x - 1 / 2) ^ 2)]; norm_num)
  simp only [Fin.sum_univ_one, one_mul, Nat.cast_one, Real.one_rpow, mul_one] at h
  convert h using 2
  ring

end CSLibExtTest.MachineLearning.Bandit.TwoStageStratifiedSamplingTests
