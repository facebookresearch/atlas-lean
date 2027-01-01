/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandau

open Filter Asymptotics MetaMathlibExt

-- No integer product resonates at a nonintegral frequency.
example (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (a : ℂ) (ha : a ≠ 0)
    (x : ℝ) (hx : 1 < x) (hn : ∀ n : ℕ, (n : ℝ) ≠ x) (E₂ E₁ τ : ℝ)
    (h₁ : ∀ s : ℂ, E₁ ≤ s.re → iteratedDeriv k F.toFun s ≠ a)
    (h₂ : ∀ s : ℂ, s.re ≤ E₂ → τ ≤ |s.im| → iteratedDeriv k F.toFun s ≠ a) :
    (fun T : ℝ ↦ ∑ᶠ ρ ∈ {ρ : ℂ | E₂ < ρ.re ∧ ρ.re < E₁ ∧ 0 < ρ.im ∧ ρ.im < T ∧
        iteratedDeriv k F.toFun ρ = a},
      (analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - a) ρ : ℂ) * (x : ℂ) ^ ρ)
      =O[atTop] Real.log := by
  simpa only [hn, and_false, ite_false, tsum_zero, mul_zero, sub_zero] using
    F.sum_aPoint_pow_of_ne_zero k hk a ha x hx E₂ E₁ τ h₁ h₂
