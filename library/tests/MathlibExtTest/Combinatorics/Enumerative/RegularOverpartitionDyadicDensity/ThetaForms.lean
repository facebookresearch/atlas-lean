/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.ThetaForms

open MetaMathlibExt.RegularOverpartitionDyadicDensity UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

-- At level 96, four factors give a weight-two form for regularity six.
example : ∃ f : ModularForm (Gamma1 96) 2, PowerSeries.coeff 0 (qExpansion 1 f) = 1 := by
  obtain ⟨_, f, _, hf⟩ := signedProduct_form (N := 96) (α := 1) (m := 1) (s := 2)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨f, ?_⟩
  rw [hf, PowerSeries.coeff_map, (signedProduct_unit _ _ _).1, map_one]

-- Expanding the linear monomial by two gives the sum at the square of the parameter.
example (q : ℂ) : HasSum (fun n => PowerSeries.coeff n
    (PowerSeries.expand 2 two_ne_zero PowerSeries.X) * q ^ n) (q ^ 2) := by
  refine sum_expand two_ne_zero _ ?_
  refine (hasSum_ite_eq (1 : ℕ) (q ^ 2)).congr_fun fun n => ?_
  by_cases h : n = 1 <;> simp [PowerSeries.coeff_X, h]
