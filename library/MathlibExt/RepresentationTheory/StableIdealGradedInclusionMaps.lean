/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedProductUnits

/-!
# Inclusion maps on ideal-power quotients

An inclusion `I ≤ J` induces a linear map from each quotient `I ^ n / I ^ (n + 1)`
to `J ^ n / J ^ (n + 1)`. These maps preserve multiplication and the degree-zero
unit, and satisfy identity and composition laws. They commute with equality
transport in the ideal-power degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR

namespace Representation.StableIdealPowerProducts

open scoped TensorProduct

variable (k : Type uK) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R]
  (I J : Ideal R) (hIJ : I ≤ J)

/-- The inclusion of the current ideal powers. -/
abbrev powerInclusion (n : ℕ) : powerSubmodule k I n →ₗ[k] powerSubmodule k J n :=
  Submodule.inclusion (show powerSubmodule k I n ≤ powerSubmodule k J n from
    Ideal.pow_right_mono hIJ n)

/-- The linear map on ideal-power quotients induced by `I ≤ J`. -/
def gradedInclusion (n : ℕ) : gradedPiece k I n →ₗ[k] gradedPiece k J n :=
  (nextSubmodule k I n).mapQ (nextSubmodule k J n) (powerInclusion k I J hIJ n) (by
    intro x hx
    change (x : R) ∈ J ^ (n + 1)
    change (x : R) ∈ I ^ (n + 1) at hx
    exact Ideal.pow_right_mono hIJ (n + 1) hx)

/-- A quotient representative keeps the same algebra value under an ideal inclusion. -/
@[simp] theorem gradedInclusion_mk (n : ℕ) (x : powerSubmodule k I n) :
    gradedInclusion k I J hIJ n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (powerInclusion k I J hIJ n x) := rfl

/-- The quotient map of a reflexive ideal inclusion is the identity. -/
@[simp] theorem gradedInclusion_refl (n : ℕ) :
    gradedInclusion k I I le_rfl n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  rfl

/-- Ideal-inclusion quotient maps compose in the order of their inclusions. -/
theorem gradedInclusion_comp (K : Ideal R) (hJK : J ≤ K) (n : ℕ) :
    (gradedInclusion k J K hJK n).comp (gradedInclusion k I J hIJ n) =
      gradedInclusion k I K (hIJ.trans hJK) n := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  rfl

/-- Inclusion commutes with equality transport of the ideal-power degree. -/
theorem gradedInclusion_cast {a b : ℕ} (h : a = b) :
    (gradedCast k J h).comp (gradedInclusion k I J hIJ a) =
      (gradedInclusion k I J hIJ b).comp (gradedCast k I h) := by
  cases h
  simp only [gradedCast_rfl, LinearMap.id_comp, LinearMap.comp_id]

/-- Inclusion maps commute with multiplication on the ideal-power quotients. -/
theorem gradedInclusion_product (a b : ℕ) :
    (gradedInclusion k I J hIJ (a + b)).comp (gradedProduct k I a b) =
      (gradedProduct k J a b).comp
        (TensorProduct.map (gradedInclusion k I J hIJ a)
          (gradedInclusion k I J hIJ b)) := by
  apply TensorProduct.ext
  intro x y
  refine Submodule.Quotient.induction_on x ?_
  intro x
  refine Submodule.Quotient.induction_on y ?_
  intro y
  rfl

/-- Inclusion maps preserve the degree-zero unit class. -/
@[simp] theorem gradedInclusion_one :
    gradedInclusion k I J hIJ 0 (oneClass k I) = oneClass k J := rfl

/-- Inclusion maps preserve the scalar coefficient map from `k`. -/
theorem gradedInclusion_unitMap :
    (gradedInclusion k I J hIJ 0).comp (unitMap k I) = unitMap k J := by
  apply LinearMap.ext
  intro r
  simp only [LinearMap.comp_apply, unitMap_apply, map_smul, gradedInclusion_one]

end Representation.StableIdealPowerProducts
