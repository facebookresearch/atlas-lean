/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.MachineLearning.Bandit.ThompsonSampling
import all CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior

/-!
# Thompson sampling for Bernoulli bandits: tests

Checks of the counts, the draw law, the maximizer, the policy and the posterior: success and pull
counts of a three-round history; measurability of the counts, of the draw law at a threshold
event and of the maximizer; the played and untouched marginals of the draw law after one success;
the maximizer of two distinct scores; probability matching with one and two arms; the Bernoulli
bandit with means `1 / 2` and `2 / 3`, its reward laws, success probabilities and means, against
the posterior predictive chances `1 / 2` of both arms before any data; the conditional allocation
of its first round for both arms; the posterior after a binary one-round history with positive
evidence; and a three-round history of Boolean outcomes, its real rewards, counts, pulls and
Bernoulli likelihood, with the factorization of the probability of such a history and the finite
sum of the probabilities of all of them.
-/

set_option linter.privateModule false

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonSampling

variable {k t : ℕ}

/-! ## Laplace's rule for the draw law -/

/- The posterior predictive chance of a success on arm `i` under the draw law, from the public
conjugacy result: Laplace's rule `(1 + s_i) / (2 + n_i)`. -/
private theorem thompsonDraw_predictive (h : History k t) (i : Fin k) :
    (Cslib.MachineLearning.Bayesian.binomialKernel 1 ∘ₘ
      (thompsonDraw h).map (Function.eval i)) {1} =
      ENNReal.ofReal ((1 + successCount i h) / (2 + pullCount i h)) := by
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  rw [thompsonDraw_eq_pi_posterior, (measurePreserving_eval _ i).map_eq]
  simpa only [one_add_one_eq_two] using
    Cslib.MachineLearning.Bayesian.posterior_predictive_betaMeasure (a := 1) (b := 1)
      zero_lt_one zero_lt_one (successCount_le_pullCount i h)

/-! ## Counts -/

/-- Three rounds with two arms: arm `0` pays `1`, arm `1` pays `0`, arm `0` pays `0`. -/
noncomputable def hist3 : History 2 3 := ![(0, 1), (1, 0), (0, 0)]

-- Arm `0`: one success in two pulls; arm `1`: no success in one pull.
example : successCount 0 hist3 = 1 ∧ pullCount 0 hist3 = 2 ∧
    successCount 1 hist3 = 0 ∧ pullCount 1 hist3 = 1 := by
  refine ⟨?_, by decide, ?_, by decide⟩ <;>
    rw [successCount, Finset.card_filter, Fin.sum_univ_three] <;> norm_num [hist3]

-- The success count of a played arm can be strictly smaller than its pull count.
example : successCount 0 hist3 < pullCount 0 hist3 := by
  have h1 : successCount 0 hist3 = 1 := by
    rw [successCount, Finset.card_filter, Fin.sum_univ_three]; norm_num [hist3]
  rw [h1, show pullCount 0 hist3 = 2 by decide]
  norm_num

/-! ## Measurability -/

-- The histories of three rounds with exactly one success on arm `0` form a measurable set.
example : MeasurableSet {h : History 2 3 | successCount 0 h = 1} :=
  measurable_successCount 0 (measurableSet_singleton 1)

-- After one round, the draw-law probability that arm `0` draws more than `1 / 2` is a measurable
-- function of the history.
example : Measurable fun h : History 2 1 ↦ thompsonDraw h {q | 1 / 2 < q 0} :=
  (Measure.measurable_coe (measurableSet_lt measurable_const (measurable_pi_apply 0))).comp
    measurable_thompsonDraw

-- The score vectors whose maximizer is arm `1` form a measurable set.
example : MeasurableSet {q : Fin 2 → ℝ | thompsonWinner q = 1} :=
  measurable_thompsonWinner (measurableSet_singleton 1)

/-! ## The draw law -/

/-- One round in which arm `0` paid `1`. -/
noncomputable def hist1 : History 2 1 := fun _ ↦ ((0 : Fin 2), (1 : ℝ))

-- After one success on arm `0`, its draw has law `Beta(2, 1)`: the played arm is updated.
example : (thompsonDraw hist1).map (Function.eval 0) = betaMeasure 2 1 := by
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  rw [thompsonDraw_eq_pi_posterior, (measurePreserving_eval _ 0).map_eq,
    Cslib.MachineLearning.Bayesian.posterior_binomialKernel_betaMeasure zero_lt_one zero_lt_one
      (successCount_le_pullCount 0 hist1)]
  norm_num [successCount, pullCount, hist1]

-- The draw of the untouched arm `1` keeps the prior law `Beta(1, 1)`.
example : (thompsonDraw hist1).map (Function.eval 1) = betaMeasure 1 1 := by
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  rw [thompsonDraw_eq_pi_posterior, (measurePreserving_eval _ 1).map_eq,
    Cslib.MachineLearning.Bayesian.posterior_binomialKernel_betaMeasure zero_lt_one zero_lt_one
      (successCount_le_pullCount 1 hist1)]
  norm_num [successCount, pullCount, hist1]

-- Identical prior laws still give the diagonal mass zero.
example (h : History 2 0) : ∀ᵐ q ∂thompsonDraw h, q 0 ≠ q 1 := by
  filter_upwards [thompsonDraw_ae_injective h] with q hq
  exact fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (hq he)

-- One success on the first arm changes only that arm's success prediction.
example : (Cslib.MachineLearning.Bayesian.binomialKernel 1 ∘ₘ
    (thompsonDraw (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : ℝ)))).map (Function.eval 0)) {1} =
      ENNReal.ofReal (2 / 3) := by
  rw [thompsonDraw_predictive]
  norm_num [successCount, pullCount]

example : (Cslib.MachineLearning.Bayesian.binomialKernel 1 ∘ₘ
    (thompsonDraw (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : ℝ)))).map (Function.eval 1)) {1} =
      ENNReal.ofReal (1 / 2) := by
  rw [thompsonDraw_predictive]
  norm_num [successCount, pullCount]

/-! ## The maximizer and probability matching -/

-- With distinct scores `1 / 3 < 2 / 3`, the maximizer is the arm of larger score.
example : thompsonWinner (![1 / 3, 2 / 3] : Fin 2 → ℝ) = 1 := by
  have h := le_thompsonWinner (![1 / 3, 2 / 3] : Fin 2 → ℝ) 1
  revert h
  generalize thompsonWinner (![1 / 3, 2 / 3] : Fin 2 → ℝ) = w
  fin_cases w <;> norm_num

-- No comparison is needed for one arm, even at a nonempty history.
example {t : ℕ} (h : History 1 t) : thompsonSampling.kernel t h {(0 : Fin 1)} = 1 := by
  rw [thompsonSampling_probability_matching]
  simpa only [show {q : Fin 1 → ℝ | ∀ j, j ≠ 0 → q j < q 0} = Set.univ by
    ext q; simp [Fin.fin_one_eq_zero]] using (measure_univ (μ := thompsonDraw h))

/- With two arms, the chances that each arm's draw beats the other's sum to one at every history:
the policy plays one of the two arms, and ties have probability zero. -/
private theorem draw_wins_two (h : History 2 t) :
    thompsonDraw h {q | ∀ j, j ≠ 0 → q j < q 0} + thompsonDraw h {q | ∀ j, j ≠ 1 → q j < q 1} =
      1 := by
  rw [← thompsonSampling_probability_matching, ← thompsonSampling_probability_matching]
  have hs := sum_measure_singleton (μ := thompsonSampling.kernel t h)
    (s := (Finset.univ : Finset (Fin 2)))
  simpa only [Fin.sum_univ_two, Finset.coe_univ, measure_univ] using hs

-- Before any data, the chance that arm `0` is played is the chance that its draw beats arm `1`'s,
-- and the two arms' chances sum to one.
example (h : History 2 0) :
    thompsonSampling.kernel 0 h {0} = thompsonDraw h {q | q 1 < q 0} ∧
      thompsonDraw h {q | q 1 < q 0} + thompsonDraw h {q | q 0 < q 1} = 1 := by
  have hs0 : {q : Fin 2 → ℝ | ∀ j, j ≠ 0 → q j < q 0} = {q | q 1 < q 0} := by
    ext q; simp [Fin.forall_fin_two]
  have hs1 : {q : Fin 2 → ℝ | ∀ j, j ≠ 1 → q j < q 1} = {q | q 0 < q 1} := by
    ext q; simp [Fin.forall_fin_two]
  refine ⟨by rw [thompsonSampling_probability_matching, hs0], ?_⟩
  simpa only [hs0, hs1] using draw_wins_two h

/-! ## The Bernoulli bandit with means `1 / 2` and `2 / 3` -/

/-- The parameters `1 / 2` and `2 / 3` of the two arms. -/
noncomputable def par : Fin 2 → unitInterval :=
  ![⟨1 / 2, Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩,
    ⟨2 / 3, Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩]

/-- The Bernoulli bandit whose arms pay `1` with probabilities `1 / 2` and `2 / 3`. -/
noncomputable abbrev bern : StochasticBandit 2 := bernoulliEnvironment fun j ↦ (par j : ℝ)

-- The reward law of arm `1` is the image of `Bin(1, 2 / 3)` in `ℝ`.
example : bern.law 1 = (binomial 1 (par 1)).map Nat.cast :=
  bernoulliEnvironment_law_eq_map_binomial par 1

-- Arm `0` pays `1` with probability `1 / 2` and arm `1` with probability `2 / 3`.
example : (bern.law 0).real {1} = 1 / 2 ∧ (bern.law 1).real {1} = 2 / 3 := by
  rw [bernoulliEnvironment_real_success, bernoulliEnvironment_real_success]
  exact ⟨rfl, rfl⟩

-- The bandit has finite means, `1 / 2` and `2 / 3`.
example : bern.HasFiniteMeans ∧ bern.mean 0 = 1 / 2 ∧ bern.mean 1 = 2 / 3 := by
  refine ⟨bernoulliEnvironment_hasFiniteMeans par, ?_, ?_⟩ <;>
    rw [bernoulliEnvironment_mean] <;> rfl

-- Before any data, the posterior predictive chance of a success is `1 / 2` on both arms, while
-- the means are `1 / 2` and `2 / 3`: the draw law does not know the means.
example (h : History 2 0) :
    (Cslib.MachineLearning.Bayesian.binomialKernel 1 ∘ₘ
        (thompsonDraw h).map (Function.eval 1)) {1} = ENNReal.ofReal (1 / 2) ∧
      bern.mean 1 = 2 / 3 := by
  refine ⟨?_, by rw [bernoulliEnvironment_mean]; rfl⟩
  rw [thompsonDraw_predictive]
  norm_num [successCount, pullCount]

-- In the first round of Thompson sampling on this bandit, the conditional chances of the two
-- arms are almost surely the chances that each arm's draw beats the other's, and they sum to one.
example :
    let P := canonicalLaw bern thompsonSampling 1
    ∀ᵐ h ∂canonicalLaw bern thompsonSampling 0,
      condDistrib (fun H : History 2 1 ↦ (H 0).1) (Fin.take 0 (by decide)) P h {0} =
          thompsonDraw h {q | ∀ j, j ≠ 0 → q j < q 0} ∧
        condDistrib (fun H : History 2 1 ↦ (H 0).1) (Fin.take 0 (by decide)) P h {0} +
          condDistrib (fun H : History 2 1 ↦ (H 0).1) (Fin.take 0 (by decide)) P h {1} = 1 := by
  filter_upwards [condDistrib_thompsonSampling bern (0 : Fin 1) 0,
    condDistrib_thompsonSampling bern (0 : Fin 1) 1] with h h0 h1
  exact ⟨h0, (congrArg₂ (· + ·) h0 h1).trans (draw_wins_two h)⟩

-- The conditional next arm has probability one when it is the only arm.
example (ν : StochasticBandit 1) :
    let P := canonicalLaw ν thompsonSampling 1
    ∀ᵐ h ∂canonicalLaw ν thompsonSampling 0,
      condDistrib (fun H : History 1 1 ↦ (H 0).1) (Fin.take 0 (by decide)) P h
        {(0 : Fin 1)} = 1 := by
  filter_upwards [condDistrib_thompsonSampling ν (0 : Fin 1) (0 : Fin 1)] with h hh
  have hu : (thompsonDraw h) {q | ∀ j : Fin 1, j ≠ 0 → q j < q 0} = 1 := by
    simp [Fin.fin_one_eq_zero]
  exact hh.trans hu

/-! ## The posterior after a binary history -/

-- A genuinely possible one-round success updates the played arm, not the other arm.
-- Under this deterministic sampling rule the binary history has prior predictive mass one half.
example :
    let π : Policy 2 :=
      ⟨fun t ↦ Kernel.const (History 2 t) (Measure.dirac 0), fun _ ↦ inferInstance⟩
    let h : History 2 1 := Fin.snoc (default : History 2 0) (0, 1)
    let prior := Measure.pi (fun _ : Fin 2 ↦ betaMeasure 1 1)
    let L := fun q ↦ canonicalLaw (bernoulliEnvironment q) π 1 {h}
    (∫⁻ q, L q ∂prior) = ENNReal.ofReal (1 / 2) ∧
      (∫⁻ q, L q ∂prior)⁻¹ • prior.withDensity L =
        Measure.pi fun j : Fin 2 ↦ if j = 0 then betaMeasure 2 1 else betaMeasure 1 1 := by
  let π : Policy 2 := ⟨fun t ↦ Kernel.const (History 2 t) (Measure.dirac 0), fun _ ↦ inferInstance⟩
  let h : History 2 1 := Fin.snoc (default : History 2 0) (0, 1)
  let prior := Measure.pi (fun _ : Fin 2 ↦ betaMeasure 1 1)
  let L := fun q ↦ canonicalLaw (bernoulliEnvironment q) π 1 {h}
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  have hL (q : Fin 2 → ℝ) : L q = Cslib.MachineLearning.Bayesian.binomialKernel 1 (q 0) {1} := by
    change canonicalLaw (bernoulliEnvironment q) π (0 + 1)
      {Fin.snoc (default : History 2 0) (0, 1)} = _
    have hu : ({default} : Set (History 2 0)) = Set.univ :=
      Set.eq_univ_of_forall fun g ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim g default)
    rw [history_atom_snoc, hu, measure_univ, one_mul]
    simpa [π] using reward_atom q 0 1
  have hE : (∫⁻ q, L q ∂prior) = ENNReal.ofReal (1 / 2) := by
    have hm := (Cslib.MachineLearning.Bayesian.binomialKernel 1).measurable_coe
      (measurableSet_singleton (1 : ℕ))
    have he := lintegral_map (μ := prior) hm (measurable_pi_apply (0 : Fin 2))
    rw [(measurePreserving_eval (fun _ : Fin 2 ↦ betaMeasure 1 1) 0).map_eq] at he
    simp_rw [hL]
    rw [← he, ← Cslib.MachineLearning.Bayesian.comp_apply_singleton,
      Cslib.MachineLearning.Bayesian.binomialKernel_one_comp_betaMeasure zero_lt_one zero_lt_one]
    norm_num
  refine ⟨hE, ?_⟩
  have hh : h = fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : ℝ)) := by
    funext j
    have hj : j = Fin.last 0 := Subsingleton.elim _ _
    rw [hj]
    exact Fin.snoc_last ..
  have hp : (∫⁻ q, L q ∂prior) ≠ 0 := by rw [hE]; norm_num
  have H := bernoulli_history_posterior π h (by simp [hh]) hp
  refine H.trans ?_
  unfold thompsonDraw
  congr 1
  funext i
  fin_cases i <;> norm_num [hh, successCount, pullCount]

/-! ### Histories of Boolean outcomes -/

-- A success on arm `1` becomes the reward `1` on arm `1`.
example : History.ofBool (fun _ : Fin 1 ↦ ((1 : Fin 2), true)) 0 = ((1 : Fin 2), (1 : ℝ)) := by
  simp [History.ofBool]

-- A three-round history of arm `0`: a success, a failure and a success.
private abbrev three : Fin 3 → Fin 2 × Bool := ![((0 : Fin 2), true), (0, false), (0, true)]

-- Two rounds with the outcome `(0, true)`.
example : boolOutcomeCount ((0 : Fin 2), true) three = 2 := by
  decide

-- The pulls of arm `0`: two successes and one failure.
example : pullCount (0 : Fin 2) (History.ofBool three) = 3 := by
  rw [pullCount_ofBool]
  decide

-- The Bernoulli likelihood at the parameters `1 / 2` and `1 / 3`.
example : bernoulliHistoryLikelihood ![(1 / 2 : ℝ), 1 / 3] three = 1 / 8 := by
  have h0 : boolOutcomeCount ((0 : Fin 2), true) three = 2 := by decide
  have h1 : boolOutcomeCount ((0 : Fin 2), false) three = 1 := by decide
  have h2 : boolOutcomeCount ((1 : Fin 2), true) three = 0 := by decide
  have h3 : boolOutcomeCount ((1 : Fin 2), false) three = 0 := by decide
  simp only [bernoulliHistoryLikelihood, Fin.prod_univ_two, h0, h1, h2, h3]
  norm_num

-- The probability of a history of Boolean outcomes is a fixed factor times its likelihood, for
-- every parameter at once.
example (π : Policy k) (h : Fin t → Fin k × Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : Fin k → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
      (canonicalLaw (bernoulliEnvironment θ) π t).real {History.ofBool h} =
        C * bernoulliHistoryLikelihood θ h :=
  exists_canonicalLaw_real_ofBool_eq π h

-- The histories of Boolean outcomes carry the whole probability.
example (π : Policy k) (θ : Fin k → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    ∑ h : Fin t → Fin k × Bool, (canonicalLaw (bernoulliEnvironment θ) π t).real
      {History.ofBool h} = 1 := by
  simpa using (integral_canonicalLaw_bernoulli_eq_sum π θ hθ (t := t) fun _ ↦ (1 : ℝ)).symm

end CSLibExtTest.MachineLearning.Bandit.ThompsonSampling
