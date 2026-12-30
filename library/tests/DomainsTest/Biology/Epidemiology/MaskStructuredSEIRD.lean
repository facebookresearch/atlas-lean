/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MaskStructuredSEIRD
import Mathlib.Tactic.NormNum

/-!
# Tests for transmission and demand in a mask-structured population
-/

namespace DomainsTest.Biology.Epidemiology.MaskStructuredSEIRD

open Domains.Biology.Epidemiology.MaskStructuredSEIRD
open scoped NNReal unitInterval

-- A recipient row carries susceptibility and its population share, a source column only
-- transmissibility. Check the two off-diagonal entries separately.
example (m : Mask) (R₀ : ℝ≥0) (f : I) :
    nextGenerationMatrix m R₀ f true false = (R₀ : ℝ) * m.rs * f ∧
    nextGenerationMatrix m R₀ f false true = (R₀ : ℝ) * (1 - (f : ℝ)) * m.rt := by
  simp [nextGenerationMatrix, Matrix.vecMulVec, Mask.susceptibility, Mask.transmissibility]

example (rt : I) (R₀ : ℝ≥0) : nextGenerationMatrix ⟨0, rt⟩ R₀ 1 = 0 := by
  ext i j
  cases i <;> simp [nextGenerationMatrix, Matrix.vecMulVec, Mask.susceptibility]

-- With 5% protection and containment, the sole populated group generates 2.25625 cases.
example :
    let r : I := ⟨19 / 20, by norm_num⟩
    let m : Mask := ⟨r, r⟩
    (m.protection : ℝ) = 1 / 20 ∧ (m.containment : ℝ) = 1 / 20 ∧
      nextGenerationMatrix m (5 / 2) 1 true true = 361 / 160 := by
  norm_num [Mask.protection, Mask.containment, nextGenerationMatrix, Matrix.vecMulVec,
    Mask.susceptibility, Mask.transmissibility]

-- Unmasked infectious contributions are 5 from non-wearers and 7 from wearers.
example :
    let x : State 16 := {
      S := fun _ => 4
      E := 0
      IP := fun j => if j then 0 else 1
      IA := fun j => if j then 2 else 0
      IS := fun _ => 1
      R := fun _ => 1
      D := fun j => if j then 1 else 0
      total := by norm_num [Fintype.sum_bool] }
    let m : Mask := ⟨⟨1 / 2, by norm_num⟩, ⟨1 / 4, by norm_num⟩⟩
    forceOfInfection m x 2 2 3 true = 27 / 128 := by
  norm_num [forceOfInfection, Fintype.sum_bool, Mask.susceptibility, Mask.transmissibility]

example (k₁ : ℝ) (cases : ℝ≥0) : (maskDemand k₁ cases cases : ℝ) = 1 / 2 := by
  simp [maskDemand, unitInterval.sigmoid, one_div]

end DomainsTest.Biology.Epidemiology.MaskStructuredSEIRD
