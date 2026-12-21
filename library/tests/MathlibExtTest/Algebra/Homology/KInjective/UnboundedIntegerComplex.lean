/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Toskua
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# A two-sided integer complex for injective-resolution clients

The original complex is `ℤ × ℤ` in every integer degree, with zero differentials.
Its coefficient map is the nonidentity diagonal map `(x, y) ↦ (2x, 3y)`.
This input has neither a lower nor an upper bound on its nonzero terms.
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex.KInjectiveTests

def coefficientLinearMap : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun p := (2 * p.1, 3 * p.2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' r p := by ext <;> simp [smul_eq_mul, mul_assoc, mul_left_comm]

def coefficientMap : ModuleCat.of ℤ (ℤ × ℤ) ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
  ModuleCat.ofHom coefficientLinearMap

def originalComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ (ℤ × ℤ)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def diagonalMap : originalComplex ⟶ originalComplex where
  f _ := coefficientMap
  comm' _ _ _ := by simp [originalComplex]

def rawPoint : ℤ × ℤ := (1, 2)

theorem diagonalMap_rawPoint (n : ℤ) : diagonalMap.f n rawPoint = (2, 6) := rfl

end CochainComplex.KInjectiveTests
