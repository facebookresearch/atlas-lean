/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.ResidenceTimesSIS
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Checks on the two-patch residence-times SIS model -/

open Domains.Biology.Epidemiology.ResidenceTimesSIS Matrix

-- The two groups exchange destinations but never meet. The risk in the second destination
-- controls the first resident group. Their populations need not be equal.
example : residenceContact !![0, 1; 1, 0] ![2, 4] ![1, 6] 0 1 = 0 ∧
    residenceContact !![0, 1; 1, 0] ![2, 4] ![1, 6] 0 0 = 3 ∧
    infectedField !![0, 1; 1, 0] ![2, 4] ![1, 6] ![2, 2] ![1, 0] 0 = 1 ∧
    patchReproductionNumber !![0, 1; 1, 0] ![2, 4] ![1, 6] ![2, 2] 0 = 3 := by
  norm_num [infectedField, residenceContact, patchReproductionNumber, mulVec, dotProduct,
    Matrix.mul_apply, vecMul, diagonal_apply, Fin.sum_univ_two]

-- With identical time allocations, both groups enter each effective population.
example : patchReproductionNumber !![1/2, 1/2; 1/2, 1/2] ![1, 3] ![2, 6] ![1, 1] 0 = 1 := by
  norm_num [patchReproductionNumber, mulVec, dotProduct, Fin.sum_univ_two]
