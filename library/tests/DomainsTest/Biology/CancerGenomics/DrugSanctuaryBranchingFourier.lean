/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DrugSanctuaryBranchingFourier

/-! # Tests for Fourier recovery of resistant cell counts -/

open Domains.Biology.CancerGenomics.DrugSanctuaryBranching MeasureTheory UnitAddTorus

namespace DomainsTest.Biology.CancerGenomics.DrugSanctuaryBranchingFourier

variable (P : Params) (hP : P.IsValid)

/-- Eq. (5)'s initial sensitive lineage has joint resistant-count probability one at `(0, 0)`. -/
theorem sensitiveLineage_zero_fourierCoeff :
    mFourierCoeff (resistantTorusGF P hP 0) (resistantFrequency (0, 0)) = 1 := by
  rw [resistantTorusGF_fourierCoeff, resistantCountLaw_zero]
  simp [MeasureTheory.measureReal_def]

private def initial : CellType → ℕ := Pi.single (1, 0) 4 + Pi.single (1, 1) 2

/-- The two grid frequencies are both nonzero and different. The state `(4, 2)` is seen as
`(1, 2)` by a grid of size three, but its true probability at `(1, 2)` is zero. -/
theorem nonzeroGridFrequency_aliases :
    resistantGridCoefficient P hP initial 0 ((1, 2) : ZMod 3 × ZMod 3) = 1 ∧
      (resistantCountLaw P hP initial 0).real {(1, 2)} = 0 := by
  rw [resistantGridCoefficient_eq_residueMass, resistantCountLaw_zero]
  have h : resistantResidue 3 (4, 2) = ((1, 2) : ZMod 3 × ZMod 3) := by decide
  simp [initial, MeasureTheory.measureReal_def, h]

/-- Swapping the two distinct frequency indices does not give the same mass. -/
theorem swappedGridFrequency_is_zero :
    resistantGridCoefficient P hP initial 0 ((2, 1) : ZMod 3 × ZMod 3) = 0 := by
  rw [resistantGridCoefficient_eq_residueMass, resistantCountLaw_zero]
  have h : resistantResidue 3 (4, 2) ≠ ((2, 1) : ZMod 3 × ZMod 3) := by decide
  simp [initial, MeasureTheory.measureReal_def, h]

example (t : ℝ) :
    populationComplexGF P hP (fun k ↦ ((if k.1 = 0 then 1 else 0 : ℝ) : ℂ)) initial t =
      (populationGF P hP noResistanceInput initial t : ℂ) :=
  populationComplexGF_ofReal P hP noResistanceInput initial t

end DomainsTest.Biology.CancerGenomics.DrugSanctuaryBranchingFourier
