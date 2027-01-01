/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeTorsionIdealClassesOnTheAffineCubicOfConstantMinusOne

import Mathlib.Tactic

open MetaMathlibExt WeierstrassCurve WeierstrassCurve.Affine

example :
    let E : Affine ℂ := ⟨0, 0, 0, 0, -1⟩
    Nat.card (Submodule.torsionBy ℤ (Additive (ClassGroup E.CoordinateRing)) (3 : ℤ)) = 9 :=
  three_torsion_ideal_basis_affine_cubic_minus_one.1

example :
    let E : Affine ℂ := ⟨0, 0, 0, 0, -1⟩
    ∀ z : Additive (ClassGroup E.CoordinateRing), (3 : ℤ) • z = 0 → z ≠ 0 →
      ∃ (x y : ℂ) (h : E.Nonsingular x y),
        (x = 0 ∨ x ^ 3 = 4) ∧ Point.toClass (.some x y h) = z := by
  intro E z hz nz
  obtain ⟨x, y, h, H, Q, _⟩ := ((flex_ideal_cubes_affine_cubic_minus_one z).mp hz).resolve_left nz
  exact ⟨x, y, h, H.imp And.left And.left, Q⟩
