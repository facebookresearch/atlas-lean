/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Quantum.Bell1964

open Bell1964 MeasureTheory InnerProductGeometry

-- A normalized deterministic model attains the boundary 0 = 0 at repeated settings.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (d : Direction) :
    let P := correlation μ (fun (_ : Direction) (_ : Ω) ↦ (1 : ℝ)) (fun _ _ ↦ -1)
    |P d d - P d d| = 1 + P d d := by
  simp [correlation]

private noncomputable def axis (i : Fin 3) : Direction := ⟨EuclideanSpace.single i 1, by simp⟩

private def spin (p : Bool) : ℝ := if p then 1 else -1

private noncomputable def response (p q r : Bool) (d : Direction) : ℝ :=
  if d.val 0 = 1 then spin p else if d.val 1 = 1 then spin q else spin r

-- Three Boolean inputs cover all eight deterministic sign assignments. Instantiate the public
-- bound on three distinct axes and check that the integral bound is attained in every case.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (p q r : Bool) :
    let A := fun (d : Direction) (_ : Ω) ↦ response p q r d
    let P := correlation μ A (fun d ω ↦ -A d ω)
    |P (axis 0) (axis 1) - P (axis 0) (axis 2)| = 1 + P (axis 1) (axis 2) := by
  dsimp only
  let f := response p q r
  have hf (d : Direction) : |f d| = 1 := by
    dsimp [f, response, spin]
    split_ifs <;> norm_num
  apply le_antisymm
  · apply bell_1964.1 μ (fun d _ ↦ f d) (fun d _ ↦ -f d)
    · exact fun _ ↦ measurable_const
    · exact fun _ ↦ measurable_const
    · exact fun d _ ↦ hf d
    · exact fun d _ ↦ by simp [hf d]
    · exact ae_of_all _ fun _ ↦ rfl
    · exact ae_of_all _ fun _ ↦ rfl
  · cases p <;> cases q <;> cases r <;> norm_num [correlation, response, spin, axis]

-- With total mass two, the product integral of two constant positive responses is two, not one.
example : correlation (Measure.dirac () + Measure.dirac ())
    (fun (_ : Unit) (_ : Unit) ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) () () = 2 := by
  norm_num [correlation, Measure.real, ENNReal.toReal_add]

-- Identical unit directions have negative, not positive, singlet correlation.
example (a : Direction) : singlet a a = -1 := by
  have h : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.prop
  simp [singlet, h]

-- The general inequality also applies to Boolean settings when anticorrelation actually fails at c.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let A := fun (_ : Bool) (_ : Ω) ↦ (1 : ℝ)
    let B := fun (s : Bool) (_ : Ω) ↦ if s then (1 : ℝ) else -1
    let P := correlation μ A B
    (∀ᵐ ω ∂μ, B true ω ≠ -A true ω) ∧ |P true false - P true true| ≤ 1 + P false true := by
  refine ⟨ae_of_all _ fun _ ↦ by norm_num, ?_⟩
  apply abs_correlation_sub_le μ _ _ (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
  · intro s ω
    norm_num
  · intro s ω
    cases s <;> norm_num
  · exact ae_of_all _ fun _ ↦ rfl

-- No perfectly anticorrelated local sign model can reproduce all singlet correlations.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Direction → Ω → ℝ) (hA : ∀ s, Measurable (A s)) (hB : ∀ s, Measurable (B s))
    (hA₁ : ∀ s ω, |A s ω| = 1) (hB₁ : ∀ s ω, |B s ω| = 1)
    (hanti : ∀ s, ∀ᵐ ω ∂μ, B s ω = -A s ω) :
    ¬ ∀ a b, correlation μ A B a b = singlet a b := by
  intro hall
  obtain ⟨a, b, c, _, _, _, _, _, _, hlt⟩ := bell_1964.{0}.2.2
  have h := bell_1964.1 μ A B hA hB hA₁ hB₁ a b c (hanti b) (hanti c)
  simp only [hall] at h
  exact (not_lt_of_ge h) hlt
