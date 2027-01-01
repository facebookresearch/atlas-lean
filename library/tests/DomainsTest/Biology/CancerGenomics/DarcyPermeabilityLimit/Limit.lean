/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Limit

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Set Filter Topology
open scoped ENNReal

-- At zero permeability the pressure equation retains the product of the phase gradient
-- and the chemical and nutrient fields.
example {M : Model 3} {χ : ℝ} {Ω : Set (E 3)} {T : ℝ} {C : ℝ≥0∞}
    {W : Family M χ Ω T C} (L : Candidate W) (hΩ : IsBoundedC3Domain Ω)
    (hΓ : ∀ t x, M.Γv t x = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ζ P, IsSobolevWitness 1 2 Ω ζ P →
      (∫ x in Ω, ∑ i, L.Dp (Pi.single i 1) t x * P (Pi.single i 1) x) =
        ∫ x in Ω, (L.μ t x + χ * L.nutrient t x) *
          ∑ i, L.Dφ (Pi.single i 1) t x * P (Pi.single i 1) x := by
  simpa using L.pressure_eq hΩ hΓ
