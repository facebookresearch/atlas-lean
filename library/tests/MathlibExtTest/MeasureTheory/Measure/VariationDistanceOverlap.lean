/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.VariationDistanceOverlap

open Set MeasureTheory

-- For equal measures any measurable separator works, including a single atom.
example : (Measure.dirac true : Measure Bool) ⊓ Measure.dirac true =
    (Measure.dirac true).restrict {false} + (Measure.dirac true).restrict {false}ᶜ :=
  IsHahnDecomposition.inf_eq_restrict_add ⟨measurableSet_singleton false, le_rfl, le_rfl⟩

-- A shared unit atom cancels: only the second atom in the first measure contributes.
example : tvDist (Measure.dirac false + Measure.dirac true) (Measure.dirac true) = 1 := by
  have h := tvDist_add_twice_inf_mass (Measure.dirac false + Measure.dirac true)
    (Measure.dirac true)
  rw [inf_eq_right.mpr (Measure.le_add_left le_rfl)] at h
  norm_num [measureReal_add_apply, Measure.real] at h ⊢
  linarith

-- Distinct probability atoms are distance two under the unhalved convention.
example : tvDist (Measure.dirac false) (Measure.dirac true) = 2 := by
  have hs : Measure.dirac false ⟂ₘ Measure.dirac true :=
    ⟨{true}, measurableSet_singleton _, by simp, by simp⟩
  simpa only [probReal_univ, one_add_one_eq_two] using
    (mutuallySingular_iff_tvDist_eq_mass_add _ _).mp hs

-- A distance of two for arbitrary probability measures forces a measurable separator.
example {μ ν : Measure Bool} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : tvDist μ ν = 2) : ∃ H : Set Bool, MeasurableSet H ∧ μ H = 0 ∧ ν Hᶜ = 0 := by
  apply (mutuallySingular_iff_tvDist_eq_mass_add μ ν).mpr
  simpa only [probReal_univ, one_add_one_eq_two] using h
