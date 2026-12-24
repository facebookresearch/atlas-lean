/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LogCorrelatedGaussianField

/-! # Tests for `MathlibExt.Probability.LogCorrelatedGaussianField`

The dimension is positive and the domain bounded; there is a continuous `g` whose kernel pairing
of every test function with itself is nonnegative; and every value of the field is integrable and
centred.
-/

open MeasureTheory TopologicalSpace
open scoped Distributions

namespace MathlibExt.Probability

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A log-correlated field lives in positive dimension. -/
example {D : Opens (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} {h : 𝓓(D, ℝ) → Ω → ℝ}
    (hh : IsLogCorrelatedGaussianField D P h) : 1 ≤ d :=
  hh.1

/-- There is no log-correlated field on `ℝ^0`. -/
example {D : Opens (EuclideanSpace ℝ (Fin 0))} {P : Measure Ω} {h : 𝓓(D, ℝ) → Ω → ℝ} :
    ¬ IsLogCorrelatedGaussianField D P h :=
  fun hh => absurd hh.1 (by decide)

/-- The domain of a log-correlated field is bounded. -/
example {D : Opens (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} {h : 𝓓(D, ℝ) → Ω → ℝ}
    (hh : IsLogCorrelatedGaussianField D P h) :
    Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin d))) :=
  hh.2.1

/-- For the witnessing `g`, continuous on `D × D`, the kernel pairing of every test function with
itself is nonnegative. -/
example {D : Opens (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} {h : 𝓓(D, ℝ) → Ω → ℝ}
    (hh : IsLogCorrelatedGaussianField D P h) :
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn (Function.uncurry g) ((D : Set (EuclideanSpace ℝ (Fin d))) ×ˢ D) ∧
      ∀ f : 𝓓(D, ℝ), 0 ≤ ∫ x, ∫ y, (Real.log ‖x - y‖⁻¹ + g x y) * f x * f y := by
  obtain ⟨-, -, g, hg, -, -, -, hcov⟩ := hh
  refine ⟨g, hg, fun f => ?_⟩
  rw [← hcov f f]
  exact integral_nonneg fun ω => mul_self_nonneg (h f ω)

/-- Every value of a log-correlated field is integrable and centred. -/
example {D : Opens (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} {h : 𝓓(D, ℝ) → Ω → ℝ}
    (hh : IsLogCorrelatedGaussianField D P h) (f : 𝓓(D, ℝ)) :
    Integrable (h f) P ∧ ∫ ω, h f ω ∂P = 0 := by
  obtain ⟨-, -, g, -, -, -, hmean, -⟩ := hh
  exact hmean f

end MathlibExt.Probability
