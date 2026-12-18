/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.MonoidAlgebra.DerivativeOperatorInvolution

import Mathlib.GroupTheory.SpecificGroups.Dihedral

open MonoidAlgebra Finset

-- In the dihedral group of order `8`, the rotation `r 1` has order `4` and the reflection
-- `sr 0` inverts it, so `τ D⁰ = -σ D⁰ τ + 3 Tr τ` in `ℤ[D₄]` with `ℓ = 3`.
example :
    of ℤ (DihedralGroup 4) (DihedralGroup.sr 0) *
        ∑ i ∈ Icc (1 : ℕ) 3, (i : ℤ) • of ℤ (DihedralGroup 4) (DihedralGroup.r 1 ^ i) =
      -(of ℤ (DihedralGroup 4) (DihedralGroup.r 1) *
          (∑ i ∈ Icc (1 : ℕ) 3, (i : ℤ) • of ℤ (DihedralGroup 4) (DihedralGroup.r 1 ^ i)) *
          of ℤ (DihedralGroup 4) (DihedralGroup.sr 0)) +
        ((3 : ℕ) : ℤ) • ((∑ i ∈ range (3 + 1), of ℤ (DihedralGroup 4) (DihedralGroup.r 1 ^ i)) *
          of ℤ (DihedralGroup 4) (DihedralGroup.sr 0)) :=
  of_mul_sum_Icc_smul_pow_eq_neg_add (by decide) (by decide)

-- `ℓ = 1` over `ℚ`, in the dihedral group of order `4`.
example :
    of ℚ (DihedralGroup 2) (DihedralGroup.sr 1) *
        ∑ i ∈ Icc (1 : ℕ) 1, (i : ℚ) • of ℚ (DihedralGroup 2) (DihedralGroup.r 1 ^ i) =
      -(of ℚ (DihedralGroup 2) (DihedralGroup.r 1) *
          (∑ i ∈ Icc (1 : ℕ) 1, (i : ℚ) • of ℚ (DihedralGroup 2) (DihedralGroup.r 1 ^ i)) *
          of ℚ (DihedralGroup 2) (DihedralGroup.sr 1)) +
        ((1 : ℕ) : ℚ) • ((∑ i ∈ range (1 + 1), of ℚ (DihedralGroup 2) (DihedralGroup.r 1 ^ i)) *
          of ℚ (DihedralGroup 2) (DihedralGroup.sr 1)) :=
  of_mul_sum_Icc_smul_pow_eq_neg_add (by decide) (by decide)

-- The trivial case `σ = τ = 1`, for every `ℓ`.
example (R : Type) [CommRing R] (G : Type) [Group G] (ℓ : ℕ) :
    of R G 1 * ∑ i ∈ Icc 1 ℓ, (i : R) • of R G ((1 : G) ^ i) =
      -(of R G 1 * (∑ i ∈ Icc 1 ℓ, (i : R) • of R G ((1 : G) ^ i)) * of R G 1) +
        (ℓ : R) • ((∑ i ∈ range (ℓ + 1), of R G ((1 : G) ^ i)) * of R G 1) :=
  of_mul_sum_Icc_smul_pow_eq_neg_add (one_pow _) (by simp)
