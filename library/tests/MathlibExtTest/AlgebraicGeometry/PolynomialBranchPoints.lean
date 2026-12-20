/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PolynomialBranchPoints

/-! Tests for the branch locus of polynomial maps on the projective line. -/

open AlgebraicGeometry CategoryTheory Polynomial
open MathlibExt.AlgebraicGeometry.ProjectiveSpace
open WantedExt.AlgebraicGeometry.PolynomialBranchPoints

universe u

variable {k : Type u} [Field k]

-- The identity has no finite critical values, so the entire chart remains.
example (j : Spec (CommRingCat.of k[X]) ⟶ (projectiveSpace k 1).left) [IsOpenImmersion j] :
    branchValueComplement X j = j.opensRange := by
  simp [branchValueComplement]
  exact j.image_top_eq_opensRange

-- The double root of the derivative of X³ removes just the origin.
example [CharZero k] (j : Spec (CommRingCat.of k[X]) ⟶ (projectiveSpace k 1).left)
    [IsOpenImmersion j] :
    branchValueComplement (X ^ 3) j = j ''ᵁ PrimeSpectrum.basicOpen X := by
  have h : derivative (X ^ 3 : k[X]) = C 3 * X ^ 2 := by
    rw [derivative_X_pow]
    simp
  rw [branchValueComplement, h, roots_C_mul_X_pow (by norm_num)]
  simp [two_smul, ← pow_two, PrimeSpectrum.basicOpen_pow]

-- Apply the extension theorem to the squaring map with a supplied affine chart.
example [IsAlgClosed k] [CharZero k]
    (j : Over.mk (Spec.map (CommRingCat.ofHom (C : k →+* k[X]))) ⟶ projectiveSpace k 1)
    [IsOpenImmersion j.left] (o : (projectiveSpace k 1).left) (hj : Set.range j.left = {o}ᶜ) :
    ∃ f : projectiveSpace k 1 ⟶ projectiveSpace k 1,
      IsFinite f.left ∧ f.left ⁻¹' {o} = {o} ∧
      FormallyUnramified (f.left ∣_ j.left ''ᵁ PrimeSpectrum.basicOpen X) := by
  obtain ⟨f, hfin, _, _, hfib, _, hu⟩ := polynomial_branch_points k (X ^ 2) (by simp) j o hj
  have h : derivative (X ^ 2 : k[X]) = C 2 * X := by
    rw [derivative_X_pow]
    simp
  have hU : branchValueComplement (X ^ 2) j.left = j.left ''ᵁ PrimeSpectrum.basicOpen X := by
    rw [branchValueComplement, h, roots_C_mul _ (by norm_num), roots_X,
      Multiset.map_singleton, Multiset.prod_singleton]
    simp
  rw [hU] at hu
  exact ⟨f, hfin, hfib, hu⟩
