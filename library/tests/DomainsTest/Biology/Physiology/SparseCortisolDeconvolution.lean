/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.SparseCortisolDeconvolution
import Mathlib.Tactic.NormNum

/-!
# Tests for the sparse deconvolution of pulsatile cortisol

The point mass at the zero noise vector is a Gaussian noise law, so `sparse_deconvolution`
gives a specification for it, the non-vacuity witness of `DeconvolutionSpecification`. Its
observation law at a feasible rate pair and a nonnegative input is the point mass at the mean
series. The last examples check the sampling minutes, a feasible rate pair, and the zero row
entries of the input-response matrix after the sampling minute.
-/

namespace DomainsTest.Biology.Physiology.SparseCortisolDeconvolution

open MeasureTheory WantedExt.Biology.SparseCortisolDeconvolutionWanted

/-- The specification for noise-free observations: the point mass at the zero noise vector. -/
private noncomputable def noiseFree : DeconvolutionSpecification (Measure.dirac 0) :=
  sparse_deconvolution _ inferInstance

-- Without noise, the observation law is the point mass at the mean series.
example (θ : Rates) (y₀ : ℝ) (u : Input) (h₂ : 0 ≤ θ.2) (h₂₁ : θ.2 < θ.1)
    (hu : u ∈ nonnegativeInputs) :
    noiseFree.observationLaw θ y₀ u = Measure.dirac (meanSeries θ y₀ u) := by
  rw [noiseFree.observationLaw_eq θ y₀ u h₂ h₂₁ hu, Measure.map_dirac' (measurable_const_add _),
    add_zero]

-- The samples are taken at minutes `10` and `1440`, first and last.
example : measurementMinute 0 = 10 ∧ measurementMinute 143 = 1440 := ⟨rfl, rfl⟩

-- An infusion rate four times the clearance rate is feasible.
example : ((4, 1) : Rates) ∈ feasibleRates := by
  norm_num [feasibleRates]

-- The row sampled at minute `10` has no response to the input at minute `11`.
example (θ : Rates) : inputResponse θ 0 10 = 0 := by
  simp [inputResponse, measurementMinute]

end DomainsTest.Biology.Physiology.SparseCortisolDeconvolution
