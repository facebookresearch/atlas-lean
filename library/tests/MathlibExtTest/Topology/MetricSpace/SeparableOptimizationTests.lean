/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.SeparableOptimization
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Tests for `MathlibExt.Topology.MetricSpace.SeparableOptimization` -/

namespace MathlibExtTest.SeparableOptimization

open Set Filter MeasureTheory MathlibExt.SeparableOptimization
open scoped Topology

-- Test section: the strategy that queries the number of values seen, on `x ↦ 2 x`, sees
-- `0, 2, 4`.
example : observations (fun v => (v.length : ℝ)) (fun x => 2 * x) 3 = [0, 2, 4] := by
  norm_num [observations]

-- Test section: one sequence of points of the unit interval has running maxima converging to the
-- supremum of every lower semicontinuous function bounded above.
example :
    ∃ x : ℕ → Icc (0 : ℝ) 1, ∀ f : Icc (0 : ℝ) 1 → ℝ, LowerSemicontinuous f →
      BddAbove (range f) → Tendsto (fun n => (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one fun i => f (x i)) atTop (𝓝 (⨆ y, f y)) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact (separableSpace_tfae_maximization.{0}.out 1 2).1
    (inferInstance : TopologicalSpace.SeparableSpace (Icc (0 : ℝ) 1))

-- Test section: on a finite space some deterministic adaptive strategy finds the supremum.
example {X : Type*} [PseudoMetricSpace X] [Finite X] [Nonempty X] :
    ∃ q ρ : List ℝ → X, ∀ f : X → ℝ, LowerSemicontinuous f → BddAbove (range f) →
      Tendsto (fun n => f (ρ (observations q f n))) atTop (𝓝 (⨆ y, f y)) :=
  (separableSpace_tfae_maximization.{0}.out 1 3).1
    (inferInstance : TopologicalSpace.SeparableSpace X)

-- Test section: on an uncountable space in which distinct points are at distance `1`, no
-- randomized adaptive strategy, with no measurability condition, has for every `1`-Lipschitz
-- function with values in `[0, 1]` and every `ε > 0` a step at which the probability that it is not
-- `ε`-optimal is less than `1`.
example {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (hd : ∀ x y : X, x ≠ y → dist x y = 1) (hX : ¬ Countable X) :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (q ρ : Ω → List ℝ → X), ∀ f : X → ℝ, LipschitzWith 1 f → (∀ y, f y ∈ Icc (0 : ℝ) 1) →
          ∀ ε > 0, ∃ n, P {ω | f (ρ ω (observations (q ω) f n)) ≤ (⨆ y, f y) - ε} < 1 := by
  intro h
  have : TopologicalSpace.SeparableSpace X := (separableSpace_tfae_maximization.out 5 1).1 h
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
  refine hX (countable_univ_iff.1 (hsc.mono fun x _ => ?_))
  obtain ⟨y, hys, hy⟩ := hsd.exists_mem_open Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
  by_contra hx
  have h1 := hd y x fun h => hx (h ▸ hys)
  rw [Metric.mem_ball] at hy
  linarith

end MathlibExtTest.SeparableOptimization
