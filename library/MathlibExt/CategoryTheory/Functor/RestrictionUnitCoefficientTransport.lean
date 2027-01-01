/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.RestrictionUnitData

/-!
# Transport the coefficient unit along an equality of the original coefficient maps
-/

public section

namespace CategoryTheory.Functor.CoefficientRestrictionUnits

variable {C : Type*} [Category* C]
variable {D : Type*} [Category* D]
variable {E : Type*} [Category* E]

/-- The pasted equation applies to a chosen arrow equal to the mapped composite's input. -/
theorem transport_coefficient (R : C ⥤ D) (H : D ⥤ E) {K L M : C} {S : D}
    (z : S ⟶ R.obj K) (p : K ⟶ L) (t : L ⟶ M)
    (hComp : H.map (z ≫ R.map (p ≫ t)) = H.map (z ≫ R.map p) ≫ H.map (R.map t))
    (u : CoefficientRestrictionUnits (CoefficientRestrictionMaps.ofFunctor R H z p t hComp))
    (h : u.sourceUnit ≫ (CoefficientRestrictionMaps.ofFunctor R H z p t hComp).composite =
      u.restriction ≫ u.coefficient ≫ u.targetUnit)
    (k : K ⟶ M) (hk : k = p ≫ t) :
    u.sourceUnit ≫ H.map (z ≫ R.map k) = u.restriction ≫ u.coefficient ≫ u.targetUnit := by
  subst k
  exact h

end CategoryTheory.Functor.CoefficientRestrictionUnits
