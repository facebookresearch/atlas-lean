/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DeepPowerSumCongruences.ArtinHasseIntegrality
import Mathlib.Tactic.NormNum

open MetaMathlibExt PowerSeries

-- The empty product at the truncation bound n = 0 is covered for every prime.
example (p : ℕ) [Fact p.Prime] :
    ¬ p ∣ (coeff 0 ((exp ℚ).subst (mk fun m : ℕ =>
      if p ^ Nat.log p m = m then (m : ℚ)⁻¹ else 0))).den :=
  artinHasse_coeff_den_not_dvd p 0

-- At p = 2 the two contributions of 1/2 to the quadratic coefficient add up to 1.
-- Check the value independently using the chain rule.
example :
    let g := mk fun m : ℕ => if 2 ^ Nat.log 2 m = m then (m : ℚ)⁻¹ else 0
    let f := (exp ℚ).subst g
    coeff 2 f = 1 ∧ ¬ 2 ∣ (coeff 2 f).den := by
  intro g f
  refine ⟨?_, artinHasse_coeff_den_not_dvd 2 2⟩
  have hg : constantCoeff g = 0 := by simp [g]
  have hf : constantCoeff f = 1 := by
    unfold f
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hg, constantCoeff_exp, map_one]
  have hd : derivative f = f * derivative g := by
    unfold f
    rw [derivative_subst (.of_constantCoeff_zero' hg), derivative_exp]
  have hg' : constantCoeff (derivative g) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, show coeff 1 g = 1 by simp [g]]
    norm_num
  have h₁ : coeff 1 f = 1 := by
    have h := congrArg (coeff 0) hd
    rw [coeff_derivative, coeff_zero_eq_constantCoeff, map_mul, hf, hg'] at h
    simpa using h
  have h := congrArg (coeff 1) hd
  rw [coeff_derivative, coeff_one_mul, hf, h₁, hg', coeff_derivative,
    show coeff 2 g = (2 : ℚ)⁻¹ by rw [coeff_mk, ite_eq_left (by decide)]; norm_num] at h
  norm_num at h
  exact mul_right_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) (by simpa using h)
