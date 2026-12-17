/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Renewal.CountCLT
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Renewal counts with simultaneous arrivals and with dependent gaps -/

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace MathlibExtTest.Probability.RenewalCountCLT

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev coin := bernoulliMeasure true false half
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ coin)
private def step (b : Bool) : ℝ := if b then 4 else 0
private abbrev X (n : ℕ) (ω : ℕ → Bool) := step (ω n)

private lemma coord (n : ℕ) : HasLaw (Function.eval n) coin P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coin) n).hasLaw

private noncomputable def process : RenewalProcess P where
  gap := X
  measurable_gap n := (measurable_of_countable step).comp (measurable_pi_apply n)
  gap_nonneg n ω := by unfold X step; split <;> norm_num
  indep_gap := iIndepFun_infinitePi (X := fun _ ↦ step) (fun _ ↦ measurable_of_countable _)
  identDistrib_gap n := ((coord n).identDistrib (coord 0)).comp (measurable_of_countable step)
  measure_gap_pos := by
    have he := (coord 0).measure_eq (p := fun b ↦ 0 < step b) (Set.to_countable _).measurableSet
    change 0 < P {ω | 0 < step (ω 0)}
    rw [he, bernoulliMeasure_apply_of_mem_of_notMem half (Set.to_countable _).measurableSet]
    · exact_mod_cast (by norm_num [half, unitInterval.coe_toNNReal] :
        0 < (unitInterval.toNNReal half : ℝ))
    · norm_num [step]
    · norm_num [step]

-- Half of the gaps vanish, so equal renewal epochs cannot be discarded. Mean two and
-- variance four give rate 1/2 and fluctuation scale sqrt(t/2), not sqrt(2t).
private theorem fair_count (x : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | ((PoissonProcess.count X t ω : ℝ) - t / 2) /
      √(t / 2) ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have h₂ : MemLp (process.gap 0) 2 P := MemLp.of_bound
    (process.measurable_gap 0).aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ by
      change ‖step (ω 0)‖ ≤ 4; cases ω 0 <;> norm_num [step])
  have hm : (∫ ω, process.gap 0 ω ∂P) = 2 := by
    have he := (coord 0).integral_comp (measurable_of_countable step).aestronglyMeasurable
    change (∫ ω, step (ω 0) ∂P) = 2
    change (∫ ω, step (ω 0) ∂P) = _ at he
    rw [he, integral_bernoulliMeasure]; norm_num [step, half]
  have hv : Var[process.gap 0; P] = 4 := by
    rw [variance_eq_sub h₂, hm]
    have he := (coord 0).integral_comp
      (measurable_of_countable (fun b ↦ step b ^ 2)).aestronglyMeasurable
    change (∫ ω, step (ω 0) ^ 2 ∂P) - 2 ^ 2 = 4
    change (∫ ω, step (ω 0) ^ 2 ∂P) = _ at he
    rw [he, integral_bernoulliMeasure]; norm_num [step, half]
  have hr : process.rate = 1 / 2 := by
    rw [process.rate_eq_inv_toReal_meanGap,
      process.meanGap_eq_of_integrable (h₂.integrable (by norm_num)), hm]; norm_num
  have hh := process.count_clt (hv ▸ (by norm_num : (0 : ℝ) < 4)) x
  rw [hr, hv] at hh
  have hhalf (a : ℝ) : (1 / 2 : ℝ) * a = a / 2 := by ring
  have root : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [root, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, hhalf, process] using hh

-- All the gaps share a single coin toss. The epochs diverge on every path, but the
-- putative epoch CLT centred at 2n fails at zero, so its count counterpart fails too.
example : let g (_ : ℕ) (b : Bool) : ℝ := if b then 1 else 2
    ¬ ∀ x : ℝ, Tendsto (fun t : ℝ≥0 ↦ coin.real {ω | ((PoissonProcess.count g t ω : ℝ) -
      (1 / 2) * t) / (1 * (1 / 2) * √((1 / 2) * t)) ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  intro g h
  have he (n : ℕ) (b : Bool) : PoissonProcess.arrivalTime g n b = n * (if b then 1 else 2) := by
    simp [PoissonProcess.arrivalTime, g]
  have hd (b : Bool) : Tendsto (fun n ↦ PoissonProcess.arrivalTime g n b) atTop atTop := by
    simp_rw [he]; apply Tendsto.atTop_mul_pos _ tendsto_natCast_atTop_atTop tendsto_const_nhds
    cases b <;> norm_num
  have hh := (renewal_epoch_count_clt_iff g (fun _ ↦ (measurable_of_countable _).aemeasurable)
    (ae_of_all _ fun b i ↦ by cases b <;> norm_num [g]) (ae_of_all _ hd)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)).2 h 0
  have heq (n : ℕ) : {ω | (PoissonProcess.arrivalTime g n ω - n / (1 / 2)) / (1 * √n) ≤ 0} =
      Set.univ := by
    apply Set.eq_univ_of_forall; intro ω; change _ / _ ≤ (0 : ℝ)
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity); rw [he]
    cases ω <;> norm_num <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  simp_rw [heq, probReal_univ, cdf_gaussianReal_zero] at hh
  have := tendsto_nhds_unique hh tendsto_const_nhds; norm_num at this

-- The first two gaps coincide and are nonconstant, but their sum is unchanged.
private noncomputable def twins (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  if n < 2 then (X 0 ω + X 1 ω) / 2 else X n ω

private lemma twins_epoch (k : ℕ) (ω : ℕ → Bool) :
    PoissonProcess.arrivalTime twins (k + 2) ω = PoissonProcess.arrivalTime X (k + 2) ω := by
  induction k with
  | zero => simp [PoissonProcess.arrivalTime, Finset.sum_range_succ, twins]
  | succ k ih =>
    rw [Nat.succ_add, PoissonProcess.arrivalTime_succ twins, PoissonProcess.arrivalTime_succ X, ih]
    simp [twins]

example (x : ℝ) : Tendsto (fun t : ℝ≥0 ↦ P.real {ω | ((PoissonProcess.count twins t ω : ℝ) -
    (1 / 2) * t) / (2 * (1 / 2) * √((1 / 2) * t)) ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have hp (n) : AEMeasurable (X n) P := (process.measurable_gap n).aemeasurable
  have hpos := ae_of_all P (fun ω n ↦ process.gap_nonneg n ω)
  have dualX := renewal_epoch_count_clt_iff X hp hpos process.ae_tendsto_arrivalTime
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
  have epoch := dualX.mpr (fun z ↦ by
    have hhalf (a : ℝ) : (1 / 2 : ℝ) * a = a / 2 := by ring
    simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, hhalf] using fair_count z)
  have same : ∀ᶠ n : ℕ in atTop, ∀ ω,
      PoissonProcess.arrivalTime twins n ω = PoissonProcess.arrivalTime X n ω := by
    filter_upwards [eventually_ge_atTop 2] with n hn ω
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact twins_epoch k ω
  have pos (n ω) : 0 ≤ twins n ω := by
    unfold twins; split
    · exact div_nonneg (add_nonneg (process.gap_nonneg 0 ω) (process.gap_nonneg 1 ω)) (by norm_num)
    · exact process.gap_nonneg n ω
  have meas (n) : AEMeasurable (twins n) P := by
    change AEMeasurable (fun ω ↦ if n < 2 then (X 0 ω + X 1 ω) / 2 else X n ω) P
    by_cases hn : n < 2
    · simpa [hn] using ((hp 0).add (hp 1)).div_const 2
    · simpa [hn] using hp n
  have td : ∀ᵐ ω ∂P, Tendsto (fun n ↦ PoissonProcess.arrivalTime twins n ω) atTop atTop := by
    filter_upwards [process.ae_tendsto_arrivalTime] with ω h
    exact h.congr' (same.mono fun n hn ↦ (hn ω).symm)
  apply (renewal_epoch_count_clt_iff twins meas (ae_of_all _ fun ω n ↦ pos n ω) td
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)).mp _ x
  intro z; apply (epoch z).congr'; filter_upwards [same] with n hn; simp_rw [hn]

-- Counts include coincident positive-indexed epochs at zero and at the threshold itself.
private def tied (n : ℕ) (_ : Unit) : ℝ := if n = 2 then 4 else if n < 4 then 0 else 1

example : PoissonProcess.count tied 0 () = 2 ∧ PoissonProcess.count tied 4 () = 4 := by
  have nn (n) : 0 ≤ tied n () := by unfold tied; split_ifs <;> norm_num
  constructor
  · apply PoissonProcess.count_of_gap _ _ _ nn
    norm_num [tied, PoissonProcess.arrivalTime, Finset.sum_range_succ]
  · apply PoissonProcess.count_of_gap _ _ _ nn
    norm_num [tied, PoissonProcess.arrivalTime, Finset.sum_range_succ]

end MathlibExtTest.Probability.RenewalCountCLT
