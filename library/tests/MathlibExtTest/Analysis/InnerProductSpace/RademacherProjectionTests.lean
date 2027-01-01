/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.RademacherProjection

/-! Tests of the index convention, fair sign law and projection on two coordinates. -/

open MathlibExt.Analysis.InnerProductSpace.RademacherProjection
open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
open MeasureTheory

namespace MathlibExtTest.Analysis.InnerProductSpace.RademacherProjectionTests

private def firstPositive (j : ℕ) : Bool := decide (j = 0)

example : sign 0 firstPositive = 1 ∧ sign 1 firstPositive = -1 := ⟨rfl, rfl⟩

example : sign 1 firstPositive = rademacherSign ℝ (fun i : Fin 2 => firstPositive i) 1 :=
  sign_eq_rademacherSign firstPositive (1 : Fin 2)

example : signMeasure {ω | sign 0 ω = 1} = 1 / 2 :=
  isRandomSignSequence_sign.2.2.2 0

example : firstRademacherProjection (coordinate 0 - (3 : ℝ) • coordinate 1) =
    coordinate 0 - (3 : ℝ) • coordinate 1 := by
  rw [map_sub, map_smul, firstRademacherProjection_coordinate, firstRademacherProjection_coordinate]

example : firstRademacherProjection (coordinate 0) =ᵐ[signMeasure] sign 0 :=
  firstRademacherProjection_coordinate_ae_eq 0

end MathlibExtTest.Analysis.InnerProductSpace.RademacherProjectionTests
