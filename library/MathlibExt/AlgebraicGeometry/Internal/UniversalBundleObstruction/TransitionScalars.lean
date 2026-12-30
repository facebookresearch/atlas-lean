/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundleTwist
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StabilityIso

@[expose] public noncomputable section

/-!
# Scalar twists of transition matrices
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

variable {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens} {x : X} (hxU : x ∈ U) (hxV : x ∉ V)
  {t : Γ(X, U)} (hunit : ∀ y ∈ U, y ≠ x → y ∈ X.basicOpen t)
  {r : ℕ}

include hxV hunit in
-- The inverse of a local parameter is regular on the overlap away from its zero.
theorem isRegularOn_ratFun_inv_inf : IsRegularOn (U ⊓ V) (ratFun hxU t)⁻¹ := by
  have hle : U ⊓ V ≤ X.basicOpen t := fun y hy ↦ hunit y hy.1 (fun h ↦ hxV (h ▸ hy.2))
  exact (isRegularOn_ratFun_inv hxU t).mono hle

-- Inverse scalar multiples of inverse matrices are still inverse.
theorem smul_mul_smul_eq_one {a b : X.functionField} (hab : a * b = 1) {A B : Matrix (Fin r) (Fin r)
    X.functionField} (hAB : A * B = 1) : (a • A) * (b • B) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, hAB, smul_smul, hab, one_smul]

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
