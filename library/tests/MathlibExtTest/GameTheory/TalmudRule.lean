/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TalmudRule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.Bankruptcy

private def claims : Fin 2 → ℝ := ![4, 10]

private def exampleEstate (E : ℝ) (h : E ∈ Set.Icc (0 : ℝ) 14) : Problem 2 where
  claim := claims
  estate := E
  claim_nonneg i := by fin_cases i <;> norm_num [claims]
  estate_nonneg := h.1
  estate_le := by norm_num [Fin.sum_univ_two, claims]; exact h.2

-- Three equal creditors must share a low estate equally, by the common cutoff and feasibility.
private def equalClaims : Problem 3 where
  claim _ := 4
  estate := 3
  claim_nonneg _ := by norm_num
  estate_nonneg := by norm_num
  estate_le := by norm_num

example (i : Fin 3) : (talmud equalClaims).val i = 1 := by
  have form := talmud_formula equalClaims
  rw [ite_eq_left (by norm_num [equalClaims])] at form
  obtain ⟨z, _, hz⟩ := form
  have hs := (talmud equalClaims).property.2
  simp_rw [hz] at hs
  norm_num [equalClaims] at hs
  rw [hz]
  change min z (4 / 2) = 1
  norm_num
  exact hs

-- When the estate has size 2, both creditors receive 1. With 12 available, each loses 1.
example : (talmud (exampleEstate 2 (by constructor <;> norm_num))).val 0 = 1 := by
  rw [talmud_unique.2.2.1]
  norm_num [garment, exampleEstate, claims]

example : (talmud (exampleEstate 12 (by constructor <;> norm_num))).val 0 = 3 := by
  rw [talmud_unique.2.2.1]
  norm_num [garment, exampleEstate, claims]
