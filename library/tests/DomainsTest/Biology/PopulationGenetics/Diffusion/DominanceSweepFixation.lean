/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation
import Domains.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem.Markov
import Mathlib.Tactic.NormNum

/-! Tests for the fixation probability of the sweep diffusion with dominance: for every `α` and
`h`, the processes sitting at `0` and at `1` solve the martingale problem, and the theorem gives
them the fixation probabilities `0` and `1`, the values of `fixationProb` at the boundaries. For
`α = 0` the sweep martingale problem is the neutral Wright–Fisher one, which the neutral
realization `modifiedProcess` solves, and the theorem gives it, started at `1 / 4`, the fixation
probability `1 / 4` for every `h`. -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb diffusionGenerator generator)
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralWrightFisherRaw
  (SamplePath rawMeasure modifiedProcess modifiedProcess_zero)
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem
  (naturalFiltration isWrightFisherSolution_zero_modifiedProcess)
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

-- A constant process at a zero of the drift and of the variance solves the martingale problem.
private theorem solution_const (b : ℝ → ℝ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1)
    (hb : b c = 0) (hcc : c * (1 - c) = 0) :
    IsWrightFisherDriftSolution b (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
      (Measure.dirac ()) (fun _ _ => c) := by
  refine ⟨fun _ _ => hc, fun _ => continuous_const, fun _ => stronglyMeasurable_const,
    fun f _ => ?_⟩
  have hz : (fun (t : ℝ≥0) (_ : Unit) => f c - f c -
      ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b (fun x => x * (1 - x)) f c) = 0 := by
    funext t ω
    simp [diffusionGenerator, hb, hcc]
  rw [hz]
  exact martingale_zero (E := ℝ) _ _

/-- The process sitting at `1` is fixed with probability `1`. -/
example (α h : ℝ) : fixationProb (sweepDrift α h) (fun x => x * (1 - x)) 1 = 1 := by
  have hX := solution_const (sweepDrift α h) 1 ⟨zero_le_one, le_rfl⟩ (by simp [sweepDrift])
    (by ring)
  rw [← measureReal_fixation_sweepDrift α h 1 Unit ⊤ (Measure.dirac ()) _ hX
    (ae_of_all _ fun _ => rfl)]
  simp

/-- The process sitting at `0` is fixed with probability `0`. -/
example (α h : ℝ) : fixationProb (sweepDrift α h) (fun x => x * (1 - x)) 0 = 0 := by
  have hX := solution_const (sweepDrift α h) 0 ⟨le_rfl, zero_le_one⟩ (by simp [sweepDrift])
    (by ring)
  rw [← measureReal_fixation_sweepDrift α h 0 Unit ⊤ (Measure.dirac ()) _ hX
    (ae_of_all _ fun _ => rfl)]
  have hset : {ω : Unit | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀,
      (fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) t ω = 1} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    exact fun t₀ h => zero_ne_one (h t₀ le_rfl)
  rw [hset]
  simp

-- Without selection the sweep generator is the neutral Wright–Fisher generator, so the neutral
-- realization solves the sweep martingale problem for `α = 0` and every `h`.
private theorem neutral_solution (h : ℝ) (x : unitInterval) :
    IsWrightFisherDriftSolution (sweepDrift 0 h) (naturalFiltration x) (rawMeasure x)
      (modifiedProcess x) := by
  obtain ⟨h1, h2, h3, h4⟩ := isWrightFisherSolution_zero_modifiedProcess x
  refine ⟨h1, h2, h3, fun f hf => ?_⟩
  have hg : ∀ y, diffusionGenerator (sweepDrift 0 h) (fun x => x * (1 - x)) f y =
      generator 0 f y := by
    intro y
    simp [diffusionGenerator, sweepDrift, generator]
  simpa only [hg] using h4 f hf

/-- An interior start: without selection, the neutral realization started at `1 / 4` is
eventually fixed with probability `1 / 4`, for every `h`. -/
example (h : ℝ) :
    (rawMeasure (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval)).real
      {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀,
        modifiedProcess ⟨1 / 4, by norm_num, by norm_num⟩ t ω = 1} = 1 / 4 := by
  rw [measureReal_fixation_sweepDrift 0 h (1 / 4) SamplePath (naturalFiltration _)
      (rawMeasure _) (modifiedProcess _) (neutral_solution h _)
      (ae_of_all _ fun ω => modifiedProcess_zero _ ω),
    fixationProb_sweepDrift 0 h ⟨by norm_num, by norm_num⟩]
  simp [sweepScale, sweepScaleDensity]

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation
