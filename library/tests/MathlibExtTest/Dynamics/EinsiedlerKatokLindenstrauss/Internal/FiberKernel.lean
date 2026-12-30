/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.FiberKernel

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.FiberKernel

namespace MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss.Internal.FiberKernel

variable {Ω T : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsFiniteMeasure P]

-- Over the identity map almost every conditional measure is carried by its own point.
example : ∀ᵐ ω ∂P, fiberKernel P id ω {ω}ᶜ = 0 := ae_fiberKernel_fiber measurable_id

-- The law of total probability is the case of the whole space.
example {π : Ω → T} (hπ : Measurable π) {A : Set Ω} (hA : MeasurableSet A) :
    ∫⁻ ω, fiberKernel P π (π ω) A ∂P = P A := by
  simpa using setLIntegral_fiberKernel (P := P) hπ hA (E := Set.univ) MeasurableSet.univ

-- For a constant sequence of maps the maximal inequality is Markov's inequality.
example {π : Ω → T} (hπ : Measurable π) {B : Set Ω} (hB : MeasurableSet B) (c : ℝ≥0∞) :
    c * P {ω | c < fiberKernel P π (π ω) B} ≤ P B := by
  simpa using mul_measure_exists_lt_fiberKernel_le (P := P) (π := fun _ ↦ π) (fun _ ↦ hπ)
    (fun _ ↦ ⟨id, measurable_id, fun _ ↦ rfl⟩) hB c

end MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss.Internal.FiberKernel
