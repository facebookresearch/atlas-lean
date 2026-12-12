/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeGlobalSections

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeGlobalSections`. -/

open AlgebraicGeometry CategoryTheory

namespace ProjectiveSchemeGlobalSectionsTest

#check @WeierstrassCurve.isIso_appTop_projectiveSchemeToSpec

/-- For an elliptic curve `E` over `K`, `H⁰(E, O_E) = K`. -/
example {K : Type} [Field K] (E : WeierstrassCurve K) [E.IsElliptic] :
    Function.Bijective
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ E.projectiveSchemeToSpec.appTop).hom :=
  (ConcreteCategory.isIso_iff_bijective _).mp E.isIso_appTop_projectiveSchemeToSpec

/-- The statement over `ℚ`, for the curve `y² = x³ - x`. -/
example : IsIso ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫
    (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).projectiveSchemeToSpec.appTop) :=
  WeierstrassCurve.isIso_appTop_projectiveSchemeToSpec _

end ProjectiveSchemeGlobalSectionsTest
