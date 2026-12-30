/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.NeuropercolationPhaseTransition
import MathlibExt.Probability.Distributions.BinomialTail

/-! # Phase transition of the neuropercolation count process -/

namespace DomainsTest.Biology.Neuroscience.NeuropercolationPhaseTransition

open WantedExt.Biology.NeuropercolationPhaseTransitionWanted
open Domains.Biology.Neuroscience.NeuropercolationMeanField
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology unitInterval

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

example : torusDistance 5 (4, 3) = 3 := by decide

example : Tendsto (fun N => (meanFieldPathLaw 0 N 1 half).real (eventuallyAt N (N ^ 2)))
    atTop (𝓝 1) := by
  obtain ⟨pc, h, _, hpc, _, _⟩ := exists_criticalProbability 0 0 1 (by simp) (by decide)
  exact h half (by rw [hpc (by decide)]; norm_num [half])

example (k : ℕ) (hk : k = 2 ∨ k = 4) :
    ∃! x, x ∈ Ioo (0 : ℝ) 1 ∧ step 0 k x = x := by
  obtain ⟨pc, _, _, _, h, _⟩ := exists_criticalProbability 0 0 k (by simp) (by omega)
  obtain ⟨hi, he, hu⟩ := h (hk.elim Or.inl fun h => Or.inr (Or.inr (Or.inl h)))
  exact ⟨pc, ⟨hi, he⟩, fun x hx => hu x hx.1 hx.2⟩

example : ∃ pc : I, (pc : ℝ) = 1 / 2 ∧
    ∀ p : I, (pc : ℝ) < p →
      Tendsto (fun N => (meanFieldPathLaw 0 N 3 p).real (eventuallyAt N (N ^ 2))) atTop (𝓝 1) := by
  obtain ⟨pc, habove, _, _, h, _⟩ := exists_criticalProbability 0 0 3 (by simp) (by decide)
  have hhalf : step 0 3 (1 / 2) = 1 / 2 := by
    rw [step_rate_zero, binomTail]
    have he : Finset.Icc 3 5 = {3, 4, 5} := by decide
    rw [he]
    norm_num [Nat.choose]
  exact ⟨pc, ((h (Or.inr (Or.inl rfl))).2.2 _ (by norm_num) hhalf).symm, habove⟩

example : Tendsto (fun N => (meanFieldPathLaw 0 N 5 half).real (eventuallyAt N 0))
    atTop (𝓝 1) := by
  obtain ⟨pc, _, hbelow, _, _, h⟩ := exists_criticalProbability 0 0 5 (by simp) (by decide)
  have hr : (0 : ℝ) ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  exact hbelow half (by rw [h rfl (by simpa using hr)]; norm_num [half])

example :
    ∃! x, x ∈ Ioo (0 : ℝ) 1 ∧ step ⟨4 * Real.log 2, by positivity⟩ 5 x = x := by
  let r : ℝ≥0 := ⟨4 * Real.log 2, by positivity⟩
  have hr : Real.log 5 < (r : ℝ) := by
    have he := Real.log_pow (2 : ℝ) 4
    norm_num at he
    change Real.log 5 < 4 * Real.log 2
    rw [← he]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hrate : (r : ℝ) = 4 * (1 : ℝ) * Real.log 2 := by
    change 4 * Real.log 2 = 4 * 1 * Real.log 2
    rw [mul_one]
  obtain ⟨pc, _, _, _, h, _⟩ := exists_criticalProbability 1 r 5 hrate (by decide)
  obtain ⟨hi, he, hu⟩ := h (Or.inr (Or.inr (Or.inr ⟨rfl, hr⟩)))
  exact ⟨pc, ⟨hi, he⟩, fun x hx => hu x hx.1 hx.2⟩

end DomainsTest.Biology.Neuroscience.NeuropercolationPhaseTransition
