/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Renewal.RewardRate
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! # Signed rewards paid at the beginning of each cycle -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
local notation "ν" => bernoulliMeasure true false half
local notation "P" => Measure.infinitePi (fun _ : ℕ ↦ ν)

private def gap (b : Bool) : ℝ := if b then 1 else 3
private def reward (b : Bool) : ℝ := if b then -3 else 1

private lemma coord_law (n : ℕ) : HasLaw (fun ω : ℕ → Bool ↦ ω n) ν P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) n).hasLaw

private noncomputable def cycles : RenewalProcess P where
  gap n ω := gap (ω n)
  measurable_gap n := (measurable_of_countable gap).comp (measurable_pi_apply n)
  gap_nonneg n ω := by cases ω n <;> norm_num [gap]
  indep_gap := iIndepFun_infinitePi (X := fun _ ↦ gap) (fun _ ↦ measurable_of_countable _)
  identDistrib_gap n := ((coord_law n).identDistrib (coord_law 0)).comp (measurable_of_countable gap)
  measure_gap_pos := by
    have h : {ω : ℕ → Bool | 0 < gap (ω 0)} = Set.univ := by
      ext ω; cases hb : ω 0 <;> norm_num [gap, hb]
    rw [h, measure_univ]; exact zero_lt_one

-- A single coin determines both the cycle duration and its payment. Including the *next*
-- payment models collection up front rather than at completion; the limit is still -1/2.
example : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
    ((∑ j ∈ Finset.range (PoissonProcess.count cycles.gap t ω), reward (ω j)) +
      reward (ω (PoissonProcess.count cycles.gap t ω))) / t) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  let R (n : ℕ) (ω : ℕ → Bool) := reward (ω n)
  let pair (b : Bool) := (gap b, reward b)
  have hi : iIndepFun (fun n ω ↦ (cycles.gap n ω, R n ω)) P :=
    iIndepFun_infinitePi (X := fun _ ↦ pair) (fun _ ↦ measurable_of_countable _)
  have hid (n) : IdentDistrib (fun ω ↦ (cycles.gap n ω, R n ω))
      (fun ω ↦ (cycles.gap 0 ω, R 0 ω)) P P :=
    ((coord_law n).identDistrib (coord_law 0)).comp (measurable_of_countable pair)
  have hint (f : Bool → ℝ) := (coord_law 0).integrable_comp (integrable_bernoulliMeasure _ _ half f)
  have hmean (f : Bool → ℝ) : (∫ ω, f (ω 0) ∂P) = (f true + f false) / 2 := by
    change (∫ ω, (f ∘ (fun z : ℕ → Bool ↦ z 0)) ω ∂P) = _
    rw [(coord_law 0).integral_comp (measurable_of_countable f).aestronglyMeasurable,
      integral_bernoulliMeasure]
    simp [half, smul_eq_mul]; ring
  have h := (cycles.ae_tendsto_reward_div (cycles.isPositiveRecurrent_iff_integrable.mpr (hint gap))
    R hi hid (hint reward) (fun t ω ↦ R (PoissonProcess.count cycles.gap t ω) ω)
    (ae_of_all _ (fun _ _ ↦ le_rfl))).1
  change ∀ᵐ ω ∂P, Tendsto _ atTop
    (𝓝 ((∫ z, reward (z 0) ∂P) / (∫ z, gap (z 0) ∂P))) at h
  rw [hmean, hmean] at h
  norm_num [reward, gap] at h
  exact h
