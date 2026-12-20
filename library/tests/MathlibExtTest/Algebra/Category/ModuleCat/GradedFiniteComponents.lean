/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.GradedFiniteComponents
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.FiniteType

/-!
# Finite homogeneous components over a weighted polynomial ring

The polynomial ring `ℚ[x₀, x₁]`, with `x₀` of weight one and `x₁` of weight two, is finitely
generated over its weight-zero part. Its regular graded module and the twist of that module by
`-3` therefore have finitely generated homogeneous components over the weight-zero part. The
regular module has the zero component in degree `-1`, and the twist puts the constant `1` in degree
`3`. A weight-zero scalar acts on a component by the multiplication of the ring.
-/

noncomputable section

open GradedModuleCat MvPolynomial
open scoped GradedModuleCat

namespace MathlibExtTest.GradedFiniteComponents

private abbrev R := MvPolynomial (Fin 2) ℚ
private abbrev w : Fin 2 → ℕ := ![1, 2]
private abbrev W := weightedHomogeneousSubmodule ℚ w

local instance instGradedAlgebraW : GradedAlgebra W := weightedGradedAlgebra ℚ w

local instance instIsScalarTowerW : IsScalarTower ℚ (W 0) R :=
  IsScalarTower.of_algebraMap_eq (R := ℚ) (S := W 0) (A := R) fun _ => rfl

local instance instFiniteTypeW : Algebra.FiniteType (W 0) R :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℚ (W 0) R

private abbrev regular := gradedRingObject (𝒜 := W)
private abbrev twisted := (shift (-3)).obj regular

local instance instFiniteRegular : Module.Finite R regular.carrier := Module.Finite.self R
local instance instFiniteTwisted : Module.Finite R twisted.carrier := Module.Finite.self R

/-- Every homogeneous component of the regular module is finitely generated over the weight-zero
part. -/
example (j : ℤ) : Module.Finite (W 0) (regular.grade j) := module_finite_grade regular j

/-- Every homogeneous component of the twist by `-3` is finitely generated over the weight-zero
part. -/
example (j : ℤ) : Module.Finite (W 0) (twisted.grade j) := module_finite_grade twisted j

/-- The regular module has the zero component in degree `-1`. -/
example (z : regular.grade (-1)) : z = 0 := by
  have h : z.1 ∈ gradedRingObjectGrade (𝒜 := W) (-1) := z.2
  rw [gradedRingObject_grade_of_neg (-1) (by decide)] at h
  exact Subtype.ext (AddSubgroup.mem_bot.1 h)

/-- The twist by `-3` puts the constant `1` in degree `3`. -/
example : (1 : R) ∈ twisted.grade 3 := by
  change (1 : R) ∈ gradedRingObjectGrade (𝒜 := W) (3 + -3)
  rw [gradedRingObject_grade_of_nonneg (3 + -3) (by decide)]
  exact isWeightedHomogeneous_one ℚ w

private theorem x₀_mem : (X 0 : R) ∈ regular.grade 1 := by
  change (X 0 : R) ∈ gradedRingObjectGrade (𝒜 := W) 1
  rw [gradedRingObject_grade_of_nonneg 1 (by decide)]
  exact isWeightedHomogeneous_X ℚ w 0

/-- The constant `2`, of weight zero, acts on `x₀` in degree one as multiplication in the ring. -/
example : ((⟨C 2, isWeightedHomogeneous_C w (2 : ℚ)⟩ : W 0) • (⟨X 0, x₀_mem⟩ : regular.grade 1) :
    regular.grade 1).1 = C 2 * X 0 := rfl

end MathlibExtTest.GradedFiniteComponents
