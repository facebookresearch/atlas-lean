/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegerDegree
import Mathlib.Data.ZMod.Basic

/-! # Integer degree: reduced degree zero, composition, and torsion coefficients -/

open AlgebraicTopology CategoryTheory

example : sphereIntegerDegree (𝟙 (TopCat.sphere.{0} 0)) = 1 := sphereIntegerDegree_id 0

-- A map through a point has integer degree zero, even for the disconnected zero-sphere.
example (n : ℕ) (a : TopCat.sphere.{0} n ⟶ TopCat.of PUnit.{1})
    (b : TopCat.of PUnit.{1} ⟶ TopCat.sphere.{0} n) : sphereIntegerDegree (a ≫ b) = 0 := by
  unfold sphereIntegerDegree
  rw [reducedSphereDegreeEndomorphism_eq_zero_of_factorization _ _ a b rfl
    (isZero_reducedSingularHomology_punit _ _ _)]
  rfl

-- The integer degree governs the composite even on coefficients of finite order.
example {n : ℕ} (f g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (x : ZMod 6) :
    reducedSphereDegreeEndomorphism (AddCommGrpCat.of (ZMod 6)) n (f ≫ g) x =
      (sphereIntegerDegree f * sphereIntegerDegree g) • x := by
  rw [reducedSphereDegreeEndomorphism_apply_eq_zsmul, sphereIntegerDegree_comp]

example {n : ℕ} (h : TopCat.sphere.{0} n ≃ₜ TopCat.sphere.{0} n) :
    sphereIntegerDegree ((TopCat.isoOfHomeo h).hom) = 1 ∨
      sphereIntegerDegree ((TopCat.isoOfHomeo h).hom) = -1 :=
  sphereIntegerDegree_eq_one_or_neg_one_of_homotopyEquiv h.toHomotopyEquiv
