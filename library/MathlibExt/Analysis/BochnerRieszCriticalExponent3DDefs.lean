/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

namespace MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

/-- Euclidean physical and frequency space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Complex-valued Schwartz functions on `ℝ³`. -/
abbrev Schwartz3 := SchwartzMap R3 ℂ

/-- The positive part `(1 - ‖ξ‖²)₊`. -/
noncomputable def radialCutoff (ξ : R3) : ℝ :=
  max (1 - ‖ξ‖ ^ 2) 0

/-- The frequency-side Bochner--Riesz multiplier applied to a Schwartz function. -/
noncomputable def bochnerRieszMultiplier
    (order : ℝ) (f : Schwartz3) (ξ : R3) : ℂ :=
  (Real.rpow (radialCutoff ξ) order : ℝ) *
    (SchwartzMap.fourierTransformCLM ℂ f) ξ

/-- The paired inverse Fourier transform of the Bochner--Riesz multiplier. -/
noncomputable def bochnerRiesz (order : ℝ) (f : Schwartz3) : R3 → ℂ :=
  FourierTransform.fourierInv (bochnerRieszMultiplier order f)

/-- The source restriction `λ > 0`. -/
def ValidOrder (order : ℝ) : Prop :=
  0 < order

/-- `λ₃,p = max {0, 3 |1/p - 1/2| - 1/2}`, including `p = ∞`. -/
noncomputable def criticalExponent (p : ENNReal) : ℝ :=
  max 0 (3 * |(p⁻¹).toReal - (1 / 2 : ℝ)| - (1 / 2 : ℝ))

/-- The concrete multiplier has a bounded extension to Mathlib's `Lᵖ(ℝ³)`. -/
def HasBoundedExtension (p : ENNReal) (hp : 1 ≤ p) (order : ℝ) : Prop :=
  letI : Fact (1 ≤ p) := ⟨hp⟩
  ValidOrder order ∧
    ∃ extension :
        Lp ℂ p (volume : Measure R3) →L[ℂ]
          Lp ℂ p (volume : Measure R3),
      ∀ f : Schwartz3,
        ∃ multiplier_integrable : Integrable (bochnerRieszMultiplier order f),
          ∃ output_mem : MemLp (bochnerRiesz order f) p (volume : Measure R3),
            extension (f.toLp p (volume : Measure R3)) =
              output_mem.toLp (bochnerRiesz order f)

/-- A threshold `Γ` with `3 ≤ Γ` such that, for every `1 ≤ p ≤ ∞` with Hölder conjugate `p'` and
`Γ ≤ max p p'`, and every order above `criticalExponent p`, the Bochner--Riesz multiplier of that
order has a bounded extension to `Lᵖ(ℝ³)` (`HasBoundedExtension`). -/
def AdmissibleGamma (Γ : ENNReal) : Prop :=
  3 ≤ Γ ∧
    ∀ (p p' : ENNReal) (hp : 1 ≤ p),
      p.HolderConjugate p' →
        Γ ≤ max p p' →
          ∀ order : ℝ, criticalExponent p < order →
            HasBoundedExtension p hp order

/-- Admissible symmetric thresholds. -/
def admissibleGammas : Set ENNReal :=
  {Γ | AdmissibleGamma Γ}

/-- `C₇₇`, the infimum of all admissible thresholds `Γ ≥ 3`. -/
noncomputable def C77 : ENNReal :=
  sInf admissibleGammas

/-- The lower bound immediate from the threshold definition. -/
def establishedLowerBound : Prop :=
  3 ≤ C77

end MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted
