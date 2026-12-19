/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.DelayedViscoelastic
import Mathlib.Tactic.NormNum

/-! Tests for the delayed visco-elastic stability bound on concrete parameters: a generic
instance with all parameters positive, the zero-substrate-friction case `η = 0` and the
zero-delay case `τ = 0`, each satisfying the bound with value `3 / 2 > 0`, plus the
corollary that no point with nonnegative real part is a characteristic root. -/

namespace DomainsTest.Biology.DelayedViscoelastic

open WantedExt.Biology.DelayedViscoelasticWanted

/-- Generic positive parameters `k₁ = 2`, `k₂ = 1`, `γ = 1`, `η = 1`, `τ = 1 / 4`
with bound value `2 + 1 - 1 * 1 - 2 * 1 * (1 / 4) = 3 / 2 > 0`: every root has
negative real part. -/
example : ∀ z : ℂ, charFun 2 1 1 1 (1 / 4) z = 0 → z.re < 0 :=
  re_neg_of_charFun_eq_zero (k₁ := 2) (k₂ := 1) (γ := 1) (η := 1) (τ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Zero substrate friction `η = 0`, where the length balance is algebraic, with
`k₁ = 1`, `k₂ = 1`, `γ = 1`, `τ = 1 / 2` and bound value
`1 + 1 - 1 * 0 - 1 * 1 * (1 / 2) = 3 / 2 > 0`. -/
example : ∀ z : ℂ, charFun 1 1 1 0 (1 / 2) z = 0 → z.re < 0 :=
  re_neg_of_charFun_eq_zero (k₁ := 1) (k₂ := 1) (γ := 1) (η := 0) (τ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Zero delay `τ = 0` with `k₁ = 1`, `k₂ = 1`, `γ = 1`, `η = 1 / 2` and bound value
`1 + 1 - 1 * (1 / 2) - 1 * 1 * 0 = 3 / 2 > 0`. -/
example : ∀ z : ℂ, charFun 1 1 1 (1 / 2) 0 z = 0 → z.re < 0 :=
  re_neg_of_charFun_eq_zero (k₁ := 1) (k₂ := 1) (γ := 1) (η := 1 / 2) (τ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Corollary of the generic instance: no point with nonnegative real part is a root. -/
example (z : ℂ) (hz : 0 ≤ z.re) : charFun 2 1 1 1 (1 / 4) z ≠ 0 := by
  intro hroot
  exact absurd
    (re_neg_of_charFun_eq_zero (k₁ := 2) (k₂ := 1) (γ := 1) (η := 1) (τ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      z hroot)
    (not_lt_of_ge hz)

end DomainsTest.Biology.DelayedViscoelastic
