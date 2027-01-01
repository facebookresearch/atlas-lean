/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.SimultaneousHoeffding
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for Hoeffding's inequality for several sequences and sample sizes at once

* **Fair coins.** For one sequence of independent fair coins with values $0$ and $1$ the
  hypotheses hold: the probability that the mean of the first $s$ tosses is at least $1/s$ away
  from $1/2$, for $s = 4$ or $s = 16$, is at most $2 e^{-1/2} + 2 e^{-1/8}$.
-/

namespace MathlibExt.Probability.SimultaneousHoeffdingTest

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.SimultaneousHoeffding
open scoped ENNReal

/-- A fair coin with values $0$ and $1$. -/
noncomputable def coin : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure coin :=
  ⟨by
    simp [coin, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top⟩

private lemma ae_coin_mem : ∀ᵐ x ∂coin, x ∈ Set.Icc (0 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_add_measure_iff.2
    ⟨(ae_dirac_iff (p := fun x => x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc).2 (by norm_num),
      (ae_dirac_iff (p := fun x => x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc).2 (by norm_num)⟩) _

private lemma integral_coin : ∫ x, x ∂coin = 1 / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  norm_num

/-- The law of a sequence of independent fair coins. -/
noncomputable def coins : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => coin

instance : IsProbabilityMeasure coins := by
  unfold coins; infer_instance

private lemma map_coins (m : ℕ) : coins.map (fun ω => ω m) = coin :=
  Measure.infinitePi_map_eval _ m

private lemma iIndepFun_coins : iIndepFun (fun (m : ℕ) (ω : ℕ → ℝ) => ω m) coins :=
  iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => id) (fun _ => measurable_id)

example :
    coins.real {ω | ∃ _i : Unit, ∃ s ∈ ({4, 16} : Finset ℕ),
        (1 : ℝ) / s ≤ |(s : ℝ)⁻¹ * ∑ m ∈ range s, ω m - 1 / 2|} ≤
      ∑ _i : Unit, ∑ s ∈ ({4, 16} : Finset ℕ), 2 * Real.exp (-2 * s * ((1 : ℝ) / s) ^ 2) := by
  refine measureReal_exists_abs_avg_sub_ge_le (Ω := ℕ → ℝ) (ι := Unit)
    (X := fun _ m ω => ω m) (μ := fun _ => 1 / 2) (c := fun s : ℕ => (1 : ℝ) / s)
    (fun _ => iIndepFun_coins) (fun _ m => (measurable_pi_apply m).aemeasurable)
    (fun _ m => ae_of_ae_map (measurable_pi_apply m).aemeasurable
      (by rw [map_coins m]; exact ae_coin_mem))
    (fun _ m => ?_) _ (fun s _ => by positivity)
  have h := integral_map (μ := coins) (measurable_pi_apply m).aemeasurable
    (aestronglyMeasurable_id (μ := coins.map (fun ω : ℕ → ℝ => ω m)))
  rw [map_coins m] at h
  simp only [id] at h
  rw [← h, integral_coin]

end MathlibExt.Probability.SimultaneousHoeffdingTest
