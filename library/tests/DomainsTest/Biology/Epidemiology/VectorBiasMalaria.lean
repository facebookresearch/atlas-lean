/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.VectorBiasMalaria
import Mathlib.Tactic.NormNum

/-! # Bed-net endpoints and the malaria threshold -/

open Domains.Biology.Epidemiology.VectorBiasMalaria

example (P : Params) (h : P.b = 0) : P.bitingRate = P.βMax ∧ P.mosquitoDeathRate = P.ηNat := by
  simp [Params.bitingRate, Params.mosquitoDeathRate, h]

example (P : Params) (h : P.b = 1) :
    P.bitingRate = P.βMin ∧ P.mosquitoDeathRate = P.ηNat + P.ηBn := by
  simp [Params.bitingRate, Params.mosquitoDeathRate, h]

-- A biased vector population at full coverage, exactly at threshold.
private noncomputable def testParams : Params :=
  ⟨1, 8, 1, 1, 2, 1, 1, 1 / 2, 1, 1, 3, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num [Set.mem_Icc]⟩

example : testParams.reproductionNumber 1 = 1 ∧ testParams.coefficients 1 = (24, 48, 0) := by
  norm_num [Params.coefficients, Params.reproductionNumber, Params.bitingRate,
    Params.mosquitoDeathRate, testParams]

example : testParams.field 1 ![1, 0, 4, 0] = 0 := by
  have h : testParams.diseaseFree = ![1, 0, 4, 0] := by
    norm_num [Params.diseaseFree, Params.mosquitoDeathRate, testParams]
  rw [← h, Params.field_diseaseFree]
