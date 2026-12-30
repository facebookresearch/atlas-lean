/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumMarkoffPoint
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.Prime

namespace MathlibExtTest.NumberTheory.NLagrangeSpectrumMarkoffPoint

open MetaMathlibExt

-- An odd largest entry: the triple `(1, 1, 1)` has `D = 5`, where `1 + (5 + √5) / 2` has norm `11`.
example : Real.sqrt 5 ∈ nLagrangeSpectrum 11 := by
  have h := (markoff_point_mem_nLagrangeSpectrum_iff_principal_norm 1 1 1 11
    (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)).1 ⟨1, 1, by norm_num⟩
  norm_num at h
  exact h

-- No other sorted triple has largest entry at most `1`, and `2` and `-2` are not squares modulo `5`.
example : Real.sqrt 5 ∉ nLagrangeSpectrum 2 := by
  intro h
  obtain ⟨u, v, huv⟩ := (markoff_point_mem_nLagrangeSpectrum_iff_principal_norm 1 1 1 2
    (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)).2 (by norm_num; exact h)
    (fun x y z hx hxy hyz _ hz hne => by
      obtain ⟨rfl, rfl, rfl⟩ : x = 1 ∧ y = 1 ∧ z = 1 := by omega
      exact absurd rfl hne)
  have key : ∀ u v : ZMod 5, u ^ 2 + 5 * u * v + 5 * v ^ 2 ≠ 2 ∧
      u ^ 2 + 5 * u * v + 5 * v ^ 2 ≠ -2 := by decide
  norm_num at huv
  rcases (abs_eq (by norm_num)).mp huv with h | h
  · exact (key u v).1 (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h)
  · exact (key u v).2 (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h)

-- An even largest entry: the triple `(1, 1, 2)` has `D = 8`, where `-1 + (8 + √8) / 2` has norm `7`.
example : Real.sqrt 8 ∈ nLagrangeSpectrum 7 := by
  have h := (markoff_point_mem_nLagrangeSpectrum_iff_principal_norm 1 1 2 7
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)).1 ⟨-1, 1, by norm_num⟩
  norm_num at h
  exact h

-- The only other triple to exclude is `(1, 1, 1)`, whose field differs since `32 / 5` is not a
-- rational square; no element has norm `3` or `-3`.
example : Real.sqrt 8 ∉ nLagrangeSpectrum 3 := by
  intro h
  obtain ⟨u, v, huv⟩ := (markoff_point_mem_nLagrangeSpectrum_iff_principal_norm 1 1 2 3
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num; exact h)
    (fun x y z hx hxy hyz hM hz hne => by
      have hy : y ≤ 2 := hyz.trans hz
      have hx2 : x ≤ 2 := hxy.trans hy
      interval_cases z <;> interval_cases y <;> interval_cases x <;> simp_all
      norm_num)
  have key : ∀ u v : ZMod 8, u ^ 2 + 8 * u * v + 14 * v ^ 2 ≠ 3 ∧
      u ^ 2 + 8 * u * v + 14 * v ^ 2 ≠ -3 := by decide
  norm_num at huv
  rcases (abs_eq (by norm_num)).mp huv with h | h
  · exact (key u v).1 (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) h)
  · exact (key u v).2 (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) h)

end MathlibExtTest.NumberTheory.NLagrangeSpectrumMarkoffPoint
