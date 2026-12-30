/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.ExpectedSubstitutionalLoad
import Mathlib.Tactic.NormNum

/-! # Generation units, absorption and the load per substitution -/

open MeasureTheory Set TotalLoad
open scoped NNReal ENNReal
open Domains.Biology.PopulationGenetics.Diffusion
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator)

namespace ExpectedSubstitutionalLoadTest

-- N = 3: six generations per unit of diffusion time, even for negative selection.
example (f : ℝ → ℝ) (x : ℝ) :
    6 * diffusionGenerator (fun y => -2 * y * (1 - y) * (1 + (1 - 2 * 1) * y))
      (fun y => y * (1 - y) / 6) f x =
      diffusionGenerator (sweepDrift (-12) 1) (fun y => y * (1 - y)) f x := by
  convert generator_in_generations (N := 3) (by norm_num) (-2) 1 f x using 1 <;> norm_num

-- A nonzero loss-endpoint deficit must not be integrated after the initial absorption.
-- At t = 0 the density field is arbitrary. At positive times the full law is an atom.
example (p : ℝ) (hp : p = 0 ∨ p = 1) (s h : ℝ) :
    let φ := fun _ _ t : ℝ => if t = 0 then (1 : ℝ) else 0
    total s h φ p = 0 ∧ (p = 1 → perFixation 1 s h φ ⟨1, by simp⟩ = 0) := by
  intro φ
  let X : ℝ≥0 → Unit → ℝ := fun _ _ => p
  let μ : Measure Unit := Measure.dirac ()
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hmem : p ∈ Icc (0 : ℝ) 1 := by rcases hp with rfl | rfl <;> simp
  have hX : IsWrightFisherDriftSolution (sweepDrift (2 * (1 * s)) h) ⊤ μ X := by
    refine ⟨fun _ _ => hmem, fun _ => continuous_const, fun _ => stronglyMeasurable_const,
      fun f _ => ?_⟩
    rcases hp with rfl | rfl <;>
      simpa [X, diffusionGenerator, sweepDrift] using (martingale_const (⊤ : Filtration ℝ≥0 _)
        μ (0 : ℝ))
  have ha : AbsorbedAt 1 μ X (fun _ => 0) := by
    refine ae_of_all _ fun ω t _ => ?_
    rcases hp with rfl | rfl <;> simp [frequency, X]
  have hd : InteriorDensity 1 p μ X φ := by
    intro t ht
    have hz : (μ.map (frequency 1 X t)).restrict (Ioo (0 : ℝ) 1) = 0 := by
      apply Measure.restrict_zero_set
      change (μ.map (fun _ => p)) (Ioo (0 : ℝ) 1) = 0
      rw [Measure.map_apply measurable_const measurableSet_Ioo]
      rcases hp with rfl | rfl <;> simp
    refine ⟨measurable_const, fun x _ => by simp [φ, ht.ne'], ?_⟩
    simp [φ, ht.ne', hz]
  obtain ⟨_, _, _, _, _, _, _, _, hend, h1⟩ :=
    loadLaw one_pos hmem hX (ae_of_all _ fun _ => rfl) ha hd
  exact ⟨hend hp, h1⟩

-- No sign restriction on the deficit or the dominance coefficient is needed.
example (N s h : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (p : Ioc (0 : ℝ) 1) :
    perFixation N s h φ p * chance N s h p = total s h φ p :=
  div_mul_cancel₀ _ (chance_pos N s h p.property).ne'

end ExpectedSubstitutionalLoadTest
