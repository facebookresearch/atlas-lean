/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.EmbeddedDepartureChain
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Clearing two customers with atomic service times -/

open ProbabilityTheory ProbabilityTheory.Queueing MeasureTheory Set Real Filter
open scoped ENNReal NNReal

private def total (n : ℕ) (ω : ℕ → ℕ) : ℕ :=
  Nat.rec 2 (fun i c ↦ c + ω i + (if c = i then 1 else 0)) n

-- Services take either zero or two units, equally likely. Starting with two customers,
-- the one-step chance of clearing is zero, but after two departures it is the square of
-- the zero-arrivals mixture mass. This is not the square of the Poisson mass at the mean rate.
example :
    let B := bernoulliMeasure (0 : ℝ≥0) 2 ⟨1 / 2, by constructor <;> norm_num⟩
    let ν := B.bind poissonMeasure
    let P := IteratedRandomMap.pathMeasure ν
    P.real {ω | total 1 ω - 1 = 0} = 0 ∧
      P.real {ω | total 2 ω - 2 = 0} = ((1 + exp (-2)) / 2) ^ 2 := by
  intro B ν P
  have : IsProbabilityMeasure ν := isProbabilityMeasure_bind measurable_poissonMeasure.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)
  have ind : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have lawA (n : ℕ) : HasLaw (fun (ω : ℕ → ℕ) ↦ ω n) ν P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) n).hasLaw
  have h := mg1_embedded_departure_chain P 1 one_pos B _ measurable_pi_apply ind
    (fun n ↦ by simpa only [one_mul] using lawA n) 2 total (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  simp only [one_mul] at h
  obtain ⟨_, hm, K, hK, mc, rows⟩ := h
  let z := ∫⁻ t : ℝ≥0, ENNReal.ofReal (exp (-(t : ℝ))) ∂B
  have val : z.toReal = (1 + exp (-2)) / 2 := by
    change (∫⁻ t : ℝ≥0, ENNReal.ofReal (exp (-(t : ℝ))) ∂B).toReal = _
    rw [← integral_eq_lintegral_of_nonneg_ae (μ := B) (f := fun t : ℝ≥0 ↦ exp (-(t : ℝ)))
      (Eventually.of_forall fun _ ↦ (exp_pos _).le)
      (by fun_prop), integral_bernoulliMeasure]; norm_num; ring
  have low (i : ℕ) : K i {0} = (Iic 1).indicator (fun _ ↦ z) i := by
    rw [rows]; by_cases hi : i ≤ 1
    · rw [indicator_of_mem hi]; simp [Nat.sub_eq_zero_of_le hi, z]
    · rw [indicator_of_notMem hi]; simp [show ¬i - 1 ≤ 0 by omega]
  have at1 : K 2 {1} = z := by rw [rows]; norm_num [z]
  have at0 : K 2 {0} = 0 := by rw [low]; simp
  have cut : K 2 (Iic 1) = z := by
    rw [show Iic (1 : ℕ) = {0} ∪ {1} by ext k; simp; omega,
      measure_union (by simp) (measurableSet_singleton _), at0, at1, zero_add]
  have p2 : (K ^ 2) 2 {0} = z ^ 2 := by
    rw [Kernel.pow_succ_apply_eq_lintegral K 1 2 (measurableSet_singleton _), pow_one]
    simp_rw [low]; rw [lintegral_indicator_const measurableSet_Iic, cut, sq]
  let X := fun n ω ↦ total n ω - n
  have law (n : ℕ) : P.map (X n) = (K ^ n) 2 := by
    have eqn := mc.map_eq_bind_pow 0 n
    change P.map (X (0 + n)) = (P.map (fun _ ↦ 2)).bind (K ^ n) at eqn
    simpa [Measure.map_const, Measure.dirac_bind (Kernel.measurable _)] using eqn
  have event (n : ℕ) : P.real {ω | X n ω = 0} = ((K ^ n) 2 {0}).toReal := by
    rw [← law, Measure.map_apply (hm n).measurable (measurableSet_singleton _)]; rfl
  constructor
  · simpa [X, at0] using event 1
  · simpa only [X, p2, ENNReal.toReal_pow, val] using event 2

-- The queue theorem also applies when each service record retains its duration as well as
-- the arrival count. Conditional on duration t, draw a Poisson count of mean rate * t.
open MathlibExt.Probability.MarkovChainChapmanKolmogorov in
example (rate : ℝ≥0) (hrate : 0 < rate) (B : Measure ℝ≥0) [IsProbabilityMeasure B] :
    let κ := poissonMeasureKernel.comap (fun t : ℝ≥0 ↦ rate * t) (by fun_prop)
    let records := B ⊗ₘ κ
    let X := fun n (ω : ℕ → ℝ≥0 × ℕ) ↦ total n (fun i ↦ (ω i).2) - n
    ∃ (hm : ∀ n, StronglyMeasurable (X n)) (K : Kernel ℕ ℕ) (_ : IsMarkovKernel K),
      IsMarkovChain X (Filtration.natural X hm) K (IteratedRandomMap.pathMeasure records) := by
  intro κ records X
  let P := IteratedRandomMap.pathMeasure records
  let A (n : ℕ) (ω : ℕ → ℝ≥0 × ℕ) := (ω n).2
  have hA (n : ℕ) : Measurable (A n) := measurable_snd.comp (measurable_pi_apply n)
  have ind : iIndepFun A P := iIndepFun_infinitePi (X := fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have marginal : HasLaw Prod.snd (B.bind fun t ↦ poissonMeasure (rate * t)) records :=
    ⟨measurable_snd.aemeasurable, Measure.snd_compProd B κ⟩
  have lawA (n : ℕ) : HasLaw (A n) (B.bind fun t ↦ poissonMeasure (rate * t)) P :=
    marginal.comp (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ records) n).hasLaw
  obtain ⟨_, hm, K, hK, mc, _⟩ := mg1_embedded_departure_chain P rate hrate B A hA ind lawA 2
    (fun n ω ↦ total n (fun i ↦ (ω i).2)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨hm, K, hK, mc⟩
