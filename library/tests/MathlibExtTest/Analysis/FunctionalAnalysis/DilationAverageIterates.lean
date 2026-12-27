/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FunctionalAnalysis.DilationAverageIterates
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

open Set Filter MeasureTheory unitInterval
open scoped Topology unitInterval

-- Jiří Lebl, Basic Analysis II, v6.3, §11.6, Exercise 11.6.7, p. 177: for a uniformly
-- equicontinuous sequence on a compact metric space, pointwise convergence implies uniform
-- convergence. Mathlib's Ascoli equivalence supplies the conclusion.
example {X : Type*} [MetricSpace X] [CompactSpace X] (F : ℕ → C(X, ℂ)) (g : X → ℂ)
    (he : UniformEquicontinuous (fun n => ⇑(F n))) (h : ∀ x, Tendsto (fun n => F n x) atTop
      (𝓝 (g x))) : TendstoUniformly (fun n => ⇑(F n)) g atTop :=
  UniformFun.tendsto_iff_tendstoUniformly.mp
    ((he.equicontinuous.tendsto_uniformFun_iff_pi atTop g).mpr (tendsto_pi_nhds.mpr h))

-- Halving the argument converges for each fixed function, yet the smallest uniform error
-- bound on the unit ball is still two, for every iteration count.
example : let a : I := ⟨1/2, by constructor <;> norm_num⟩
    let μ := Measure.dirac a
    (∀ f : C(I, ℝ), Tendsto (fun n : ℕ => (dilationAverage μ)^[n] f) atTop
      (𝓝 (ContinuousMap.const I (f 0)))) ∧ ∀ (n : ℕ) (B : ℝ),
      (∀ f : C(I, ℝ), ‖f‖ ≤ 1 → ∀ x, |(dilationAverage μ)^[n] f x - f 0| ≤ B) ↔ 2 ≤ B := by
  intro a μ
  have ha : a ≠ 0 := by intro he; have hh := congrArg Subtype.val he; norm_num [a] at hh
  constructor
  · apply (tendsto_iterate_dilationAverage_iff μ).mpr
    norm_num [μ, integral_dirac, a]
  · intro n B; rw [iterate_dilationAverage_bound_iff]; norm_num [μ, measureReal_def,
      Measure.dirac_apply, indicator_apply, ha]

-- Pure dilation by one does not have the asserted convergence on all continuous functions.
example : ¬ ∀ f : C(I, ℝ), Tendsto (fun n : ℕ => (dilationAverage (Measure.dirac 1))^[n] f) atTop
    (𝓝 (ContinuousMap.const I (f 0))) := by
  rw [tendsto_iterate_dilationAverage_iff]; simp

-- The other endpoint projects exactly after one step, even on the whole unit ball.
example (f : C(I, ℝ)) (x : I) : dilationAverage (Measure.dirac 0) f x = f 0 := by
  simp [dilationAverage]

example (n : ℕ) (hn : 0 < n) : ∀ f : C(I, ℝ), ‖f‖ ≤ 1 → ∀ x : I,
    |(dilationAverage (Measure.dirac 0))^[n] f x - f 0| ≤ 0 := by
  apply (iterate_dilationAverage_bound_iff _ _ _).mpr
  simp [measureReal_def, hn.ne']

-- A fair mixture of the zero and identity dilations has a genuinely intermediate error.
example : ∃ μ : Measure I, ∃ _ : IsProbabilityMeasure μ,
    μ = (2 : ENNReal)⁻¹ • Measure.dirac 0 + (2 : ENNReal)⁻¹ • Measure.dirac 1 ∧
    ∀ B : ℝ, (∀ f : C(I, ℝ), ‖f‖ ≤ 1 → ∀ x, |(dilationAverage μ)^[2] f x - f 0| ≤ B) ↔
      1 / 2 ≤ B := by
  let μ : Measure I := (2 : ENNReal)⁻¹ • Measure.dirac 0 + (2 : ENNReal)⁻¹ • Measure.dirac 1
  let hμ : IsProbabilityMeasure μ := ⟨by norm_num [μ, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨μ, hμ, rfl, fun B => ?_⟩
  rw [iterate_dilationAverage_bound_iff]
  norm_num [μ, measureReal_def, Measure.dirac_apply, indicator_apply]
