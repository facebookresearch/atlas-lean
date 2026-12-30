/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.JacobiTheta.EtaProductComparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MetaMathlibExt.EtaProducts

private def scales : Scales 2 4 where
  level i := ![1, 2] i
  level_pos i := by fin_cases i <;> decide
  level_dvd i := by fin_cases i <;> decide
  four_dvd := dvd_refl _

-- The discriminant η(z)^24: a zero exponent at the second dilation is allowed.
example : ∃ F : ModularForm (CongruenceSubgroup.Gamma0 4) 12,
    ⇑F = etaPowers scales (fun i => 2 * ![12, 0] i) :=
  etaPowers_modular scales ![12, 0] 12 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
example : let x : ℤ := 2 ^ 768
    (packedEta scales ![24, 0] - (x - 24 * x ^ 2 + 252 * x ^ 3)) % x ^ 4 = 0 := by
  decide +kernel

-- E₂(z) - 2 E₂(2z) has negative constant coefficient, and both summands
-- contribute at degree two.
private lemma balanced : ∑ i, ((![1, -2] i : ℤ) : ℂ) / (scales.level i : ℂ) = 0 := by
  norm_num [Fin.sum_univ_succ, scales]

example : HasPack (eisensteinForm scales ![1, -2] balanced)
    (packedEisenstein scales ![1, -2]) 140000000000 :=
  hasPack_eisenstein scales ![1, -2] balanced (by decide) (by intro i; fin_cases i <;> decide)

set_option maxRecDepth 8000 in
example : let x : ℤ := 2 ^ 768
    (packedEisenstein scales ![1, -2] + 1 + 24 * x + 24 * x ^ 2) % x ^ 3 = 0 := by
  decide +kernel
