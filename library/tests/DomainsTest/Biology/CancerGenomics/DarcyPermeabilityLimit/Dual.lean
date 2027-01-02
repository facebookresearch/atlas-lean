/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Dual

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

-- A vanishing form has one exceptional set for all Sobolev tests.
example {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) {T : ℝ}
    (A : Option (Fin 3) → ℝ → E 3 → ℝ)
    (ha : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j, MemLp (A j t) 2 (volume.restrict Ω))
    (he : ∀ φ : E 3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), formValue Ω A t φ (fun m => mixedDeriv m φ) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ζ D, IsSobolevWitness 1 2 Ω ζ D →
      formValue Ω A t ζ D = 0 := by
  have hz (t : ℝ) (ζ : E 3 → ℝ) (D : (Fin 3 → ℕ) → E 3 → ℝ) :
      formValue Ω 0 t ζ D = 0 := by simp [formValue]
  simpa only [hz] using extend_forms (B := 0) hΩ ha
    (Eventually.of_forall fun _ _ => MemLp.zero)
    (fun φ hd hc => by simpa only [hz] using he φ hd hc)
