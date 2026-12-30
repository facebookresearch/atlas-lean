/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.WavePinning
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum

/-! Tests for the wave-pinning model of GTPase polarization. -/

open Domains.Biology.PatternFormation.WavePinning
open MeasureTheory Set
open scoped NNReal

namespace DomainsTest.Biology.PatternFormation.WavePinning

-- Without active GTPase the activation rate is the basal rate `k`.
example (k γ : ℝ) : activationRate k γ 2 0 = k := by
  rw [activationRate_def]
  norm_num

-- With `k = 1`, `γ = 2` and `n = 2`, the activation rate at `u = 1` is `2`.
example : activationRate 1 2 2 1 = 2 := by
  rw [activationRate_def]
  norm_num

-- The unit ball of the plane is a bounded measurable set of positive volume.
private theorem ball_facts :
    MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨measurableSet_ball, Metric.isBounded_ball, Metric.measure_ball_pos _ _ one_pos⟩

-- With `k = 1`, `γ = 2`, `n = 2`, `η = 1` and degradation and synthesis rates `θ = α = 1`, the
-- constant fields `u = v = 1` on the unit ball form a weak solution of the non-conservative
-- extension, so the weak formulation is not vacuous.
example (δ : ℝ) : IsWeakSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) δ 1 2 1 1 1 2
    (fun _ _ => 1) (fun _ _ => 1) := by
  obtain ⟨hm, hb, hpos⟩ := ball_facts
  have h := ((wave_pinning_model (δ := δ) (k := 1) (γ := 2) (η := 1) (θ := 1) (α := 1) (n := 2)
    hm hb).2.2.2 one_pos (by norm_num) one_pos hpos).1 1 1
  have hA : activationRate 1 2 2 1 = 2 := by
    rw [activationRate_def]
    norm_num
  refine h.mpr ⟨by norm_num, ?_⟩
  rw [hA]
  norm_num

-- Equal reaction rates at the same active level force equal inactive levels.
example (v₁ v₂ : ℝ) (h : reaction 1 2 1 2 1 v₁ = reaction 1 2 1 2 1 v₂) : v₁ = v₂ :=
  (wave_pinning_model (Ω := (∅ : Set (EuclideanSpace ℝ (Fin 1)))) (δ := 0) (θ := 0) (α := 0)
    MeasurableSet.empty Bornology.isBounded_empty).2.2.1 one_pos (by norm_num) 1 h

end DomainsTest.Biology.PatternFormation.WavePinning
