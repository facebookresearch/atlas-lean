/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SlowestFirstPassage.Moments
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Exponential passage times and the second slowest observation -/

open MeasureTheory ProbabilityTheory Real Filter Topology Asymptotics
open WantedExt.Biology.SlowestFirstPassageWanted SlowestFirstPassage

noncomputable section
namespace SlowestFirstPassageTest

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
local notation "P" => Measure.infinitePi (fun _ : ℕ => expMeasure 1)

private def E (i : ℕ) (ω : ℕ → ℝ) := ω i

private theorem meas (i : ℕ) : Measurable (E i) := measurable_pi_apply _

private theorem law (i : ℕ) : HasLaw (E i) (expMeasure 1) P :=
  ⟨(meas i).aemeasurable, Measure.infinitePi_map_eval _ _⟩

private theorem indep : iIndepFun E P :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) fun _ => measurable_id

private theorem same (i : ℕ) : IdentDistrib (E i) (E 0) P P := (law i).identDistrib (law 0)

private theorem positive : ∀ᵐ ω ∂P, 0 < E 0 ω := by
  have h : ∀ᵐ ω ∂P, ∀ i, 0 < E i ω := PoissonProcess.ae_interarrival_pos
    (r := 1) one_pos (by simpa using law)
  exact h.mono fun _ h => h 0

private theorem survival {t : ℝ} (ht : 0 ≤ t) : (P).real {ω | t < E 0 ω} = exp (-t) := by
  rw [show {ω | t < E 0 ω} = {ω | E 0 ω ≤ t}ᶜ by ext; simp,
    measureReal_compl (measurableSet_le (meas 0) measurable_const), probReal_univ,
    measureReal_le_of_hasLaw_expMeasure one_pos (law 0) ht, one_mul, sub_sub_cancel]

private theorem asymptotic : (fun t => (P).real {ω | t < E 0 ω}) ~[atTop]
    (fun t : ℝ => 1 * ((1 : ℝ) * t) ^ (-(0 : ℝ)) * exp (-1 * t)) := by
  apply EventuallyEq.isEquivalent
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [survival ht]

-- Two unit-rate times: the second slowest is the minimum, of mean 1/2. The shift adds 1.
example : (∫ ω, slowestOrderStatistic E 1 2 ω + 1 ∂P) = 3 / 2 := by
  have h := exponential_reference_moments P E meas indep one_pos law (exp_pos 1)
    (show 1 < 2 by decide)
  norm_num [harmonic, Finset.sum_range_succ] at h
  exact h.1

-- The third centered moment is signed. The centering need only agree up to o(1).
example : Tendsto (fun n : ℕ => ∫ ω,
    (slowestOrderStatistic E 1 n ω - (log n + 1 / (n : ℝ))) ^ 3 ∂P) atTop
      (𝓝 (∫ ω, logArrival E 1 ω ^ 3 ∂P)) := by
  have h := slowest_firstPassage_moments P P E meas indep same positive E meas indep law
    1 1 0 one_pos one_pos asymptotic 1
  have hb : Tendsto (fun n : ℕ => log n + 1 / (n : ℝ) - referenceCenter 1 0 n) atTop (𝓝 0) := by
    simpa [referenceCenter] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [one_mul] using (h.1 _ hb 3 (by decide)).2.2.1

-- For k = 1 the mean differs from the maximum's mean by one time unit.
example : (∫ ω, logArrival E 1 ω ∂P) = eulerMascheroniConstant - 1 := by
  have h := slowest_firstPassage_moments P P E meas indep same positive E meas indep law
    1 1 0 one_pos one_pos asymptotic 1
  simpa [harmonic] using h.2.1

-- Clipping at one creates an atom. Above it the tail is exp(1) exp(-2t), so the shift
-- cancels H₁ and the comparison mean for the second slowest time is Hₙ/2.
example :
    let τ := fun i ω => max 1 ((E i ω + 1) / 2)
    (fun n => (∫ ω, slowestOrderStatistic τ 1 n ω ∂P) - (harmonic n : ℝ) / 2)
      =O[atTop] (fun n => (n : ℝ) ^ (-(2 : ℝ))) := by
  intro τ
  let f := fun x : ℝ => max 1 ((x + 1) / 2)
  have hf : Measurable f := (measurable_const.max ((measurable_id.add_const 1).div_const 2))
  have hi : iIndepFun τ P := indep.comp (fun _ => f) (fun _ => hf)
  have hd : ∀ i, IdentDistrib (τ i) (τ 0) P P := fun i => (same i).comp hf
  have hp : ∀ᵐ ω ∂P, 0 < τ 0 ω := ae_of_all _ fun _ => zero_lt_one.trans_le (le_max_left _ _)
  have hg : (fun t => (P).real {ω | t < τ 0 ω} - exp 1 * exp (-2 * t)) =O[atTop]
      (fun t => exp (-6 * t)) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have he : {ω | t < τ 0 ω} = {ω | 2 * t - 1 < E 0 ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, τ, lt_max_iff, ht.not_gt, false_or]
      constructor <;> intro h <;> linarith
    rw [he, survival (by linarith), ← exp_add, show -(2 * t - 1) = 1 + -2 * t by ring]
    simp
  have h := slowest_firstPassage_spectral_gap P τ (fun i => hf.comp (meas i)) hi hd hp
    (exp 1) 2 6 (exp_pos _) (by norm_num) (by norm_num) hg 1
  simpa only [show (harmonic 1 : ℝ) = 1 by norm_num [harmonic], log_exp, sub_add_cancel,
    show (6 : ℝ) / 2 - 1 = 2 by norm_num] using h.1

end SlowestFirstPassageTest
