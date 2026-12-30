/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RogersRamanujanTheta

open MetaMathlibExt PowerSeries

-- At degree three the central theta shift first contributes. On the product side
-- the first three correction terms contribute 5 times (40 - 330 + 350).
example :
    let ψ := triangularThetaSeries
    let τ := ψ - 5 * X ^ 3 * expand 25 (by decide) ψ
    let ρ := ψ ^ 2 - 5 * X * expand 5 (by decide) ψ ^ 2
    coeff 3 ((16 * ψ ^ 5 - τ * (τ ^ 4 + 5 * τ ^ 2 * ρ + 5 * ρ ^ 2)) *
      qEulerProduct 5 * qEulerProduct 25) = 300 := by
  have h := rogersRamanujan_theta_coeff_eta_quotient
  dsimp only at h ⊢
  rw [h]
  have h₀ : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_qEulerProduct (by decide)]
  have hψ := coeff_triangularThetaSeries_small.1
  have hm (n : ℕ) (a b : ℤ⟦X⟧) : coeff n (a * b) =
      ∑ i ∈ Finset.range (n + 1), coeff i a * coeff (n - i) b := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun i j ↦ coeff i a * coeff j b)]
  have m₀ (a b : ℤ⟦X⟧) : coeff 0 (a * b) = coeff 0 a * coeff 0 b := by
    simp
  have m₁ (a b : ℤ⟦X⟧) : coeff 1 (a * b) = coeff 0 a * coeff 1 b + coeff 1 a * coeff 0 b := by
    rw [hm]; norm_num [Finset.sum_range_succ]
  have m₂ (a b : ℤ⟦X⟧) : coeff 2 (a * b) =
      coeff 0 a * coeff 2 b + coeff 1 a * coeff 1 b + coeff 2 a * coeff 0 b := by
    rw [hm]; norm_num [Finset.sum_range_succ]
  have m₃ (a b : ℤ⟦X⟧) : coeff 3 (a * b) = coeff 0 a * coeff 3 b + coeff 1 a * coeff 2 b +
      coeff 2 a * coeff 1 b + coeff 3 a * coeff 0 b := by
    rw [hm]; norm_num [Finset.sum_range_succ]
  have ho (n a : ℕ) [Nat.AtLeastTwo a] : coeff n (ofNat(a) : ℤ⟦X⟧) =
      if n = 0 then (ofNat(a) : ℤ) else 0 := coeff_C n _
  norm_num [ho, qEulerProduct_eq_expand 5 (by decide),
    qEulerProduct_eq_expand 25 (by decide),
    qEulerProduct_one, pow_succ, m₀, m₁, m₂, m₃, coeff_expand, coeff_X, h₀, hψ,
    coeff_pentagonalSeries_one, coeff_pentagonalSeries_two, coeff_pentagonalSeries_three]
