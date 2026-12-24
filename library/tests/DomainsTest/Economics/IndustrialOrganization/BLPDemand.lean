/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.BLPDemand
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the BLP random-coefficients logit demand model

A one-product market whose consumers all have the same tastes (a Dirac taste distribution) and
no taste interaction reduces to the plain logit model: at mean utility `0` the market share is
`1/2`, and the outside share is positive.
-/

open MeasureTheory
open Domains.Economics.IndustrialOrganization.BLPDemand

namespace DomainsTest.Economics.IndustrialOrganization.BLPDemand

/-- One product, one characteristic, one taste dimension, a Dirac taste distribution at `0`,
and no taste interaction. -/
noncomputable def toyModel : BLPDemandModel 1 1 1 Unit where
  one_le := le_rfl
  x := fun _ _ => 0
  p := fun _ => 0
  ξ := fun _ => 0
  β := fun _ => 0
  α := 0
  Pν := Measure.dirac 0
  isProbabilityMeasure_Pν := inferInstance
  μ := fun _ _ _ _ => 0
  measurable_μ := fun _ _ _ => measurable_const

example : toyModel.meanUtility 0 = 0 := by
  simp [BLPDemandModel.meanUtility, toyModel]

example : toyModel.marketShare () (fun _ => 0) 0 = 1 / 2 := by
  simp only [BLPDemandModel.marketShare, BLPDemandModel.choiceProb, toyModel, integral_dirac]
  norm_num

example : toyModel.marketShare () (fun _ => 0) ∈ openSimplex 1 ∧
    0 < toyModel.outsideShare () (fun _ => 0) :=
  toyModel.marketShare_mem_openSimplex () _

end DomainsTest.Economics.IndustrialOrganization.BLPDemand
