/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.NeuropercolationMeanField
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Checks for the closed-neighborhood annealed update -/

open Domains.Biology.Neuroscience.NeuropercolationMeanField ProbabilityTheory Filter Set
open MeasureTheory
open scoped NNReal Topology unitInterval

-- Without extras, each of the 32 local activity strings has probability 1/32.
-- Each numerator counts strings reaching the indicated threshold, independently of the formula.
private theorem fiveFairBits : (fun k : Fin 6 => step 0 k (1 / 2)) =
    ![1, 31 / 32, 26 / 32, 16 / 32, 6 / 32, 1 / 32] := by
  funext k
  fin_cases k <;> rw [step_rate_zero, binomTail] <;>
    norm_num [Finset.sum_Icc_succ_top, Nat.choose, Matrix.cons_val_succ]

private theorem centerMatters : step 0 1 (1 / 2) ≠ 15 / 16 := by
  rw [step_rate_zero, binomTail]
  norm_num [Finset.sum_Icc_succ_top, Nat.choose]

private theorem cornerCases : step 0 0 0 = 1 ∧ step 0 1 0 = 0 ∧ step 0 5 1 = 1 :=
  ⟨step_zero .., step_at_zero _ (by decide), step_at_one _ (by decide)⟩

-- One extra-neighbor intensity of two, half activity: the thinned mean is one.
private theorem positiveIntensity : step 2 2 (1 / 2) = 1 - 7 / 32 * Real.exp (-1) := by
  let p : I := ⟨1 / 2, by constructor <;> norm_num⟩
  rw [step_eq_finite 2 2 p]
  norm_num [p, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  ring

-- At the neutral linear slope, test the actual direction of motion, not just the derivative.
private theorem criticalMovesAway (r : ℝ≥0) (hr : (r : ℝ) = Real.log 5) :
    ∃ δ > (0 : ℝ), ∀ e ∈ Ioc (0 : ℝ) δ, step r 5 (1 - e) < 1 - e := by
  obtain ⟨δ, hδ, hb⟩ := critical_growth r hr
  have hlog : 1 < Real.log 5 := (Real.lt_log_iff_exp_lt (by norm_num)).2
    (lt_trans Real.exp_one_lt_three (by norm_num))
  refine ⟨δ, hδ.1, fun e he => ?_⟩
  have hg := hb e he
  have hp : 0 < (3 * Real.log 5 - 2) / 2 * e ^ 2 :=
    mul_pos (by linarith) (pow_pos he.1 _)
  linarith

-- Realize the hypotheses on each degree fiber by the product of Bernoulli laws.
private theorem productBits (r : ℝ≥0) (p : I) (k : ℕ) :
    step r k p = ∫ n, (Measure.pi (fun _ : Fin (n + 5) => bernoulliMeasure true false p)).real
      {w | k ≤ {i | w i = true}.ncard} ∂poissonMeasure r := by
  let μ (n : ℕ) := fun _ : Fin (n + 5) => bernoulliMeasure true false p
  let E (n : ℕ) (i : Fin (n + 5)) : Set (Fin (n + 5) → Bool) := Function.eval i ⁻¹' {true}
  have hm (n) (i : Fin (n + 5)) : MeasurableSet (E n i) := (measurable_pi_apply i) (.singleton _)
  apply step_eq_average_event r k p (fun n => Measure.pi (μ n)) E hm
  · intro n
    have hi : iIndepFun (fun (i : Fin (n + 5)) (ω : Fin (n + 5) → Bool) => ω i)
        (Measure.pi (μ n)) :=
      iIndepFun_pi (X := fun _ : Fin (n + 5) => id) (fun _ => measurable_id.aemeasurable)
    apply (iIndepSet_iff_meas_biInter (hm n)).2
    intro s
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi) s (sets := fun _ => {true})
      (fun _ _ => .singleton _)
  · intro n i
    change (Measure.pi (μ n)).real (Function.eval i ⁻¹' {true}) = _
    rw [← map_measureReal_apply (measurable_pi_apply i) (.singleton _),
      (measurePreserving_eval (μ n) i).map_eq]
    simp [μ]
