/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Filtration.FiniteColimitMap
public import MathlibExtTest.CategoryTheory.Filtration.IntegerFiniteGradedComparison

/-!
# The original noninvertible integer coefficient on the finite colimit

The original filtration and its seventeen graded assertions are unchanged.
Native colimit descent on that same finite filtration retains the actual
coefficient `(x,y) ↦ (2x,y)`. Its first-unit vector reads two, the map is
nonzero, and it is not epic. No underlying isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.FilteredObject

namespace MathlibExtTest.IntegerFiniteGradedComparison

/-- The original first-unit vector has the same literal coordinate after colimit descent. -/
theorem finite_colimit_doubled_first_unit_read :
    (biprod.fst : F.X ⟶ Z)
      (finiteFilteredCoconeMap doubled ((biprod.inl : Z ⟶ F.X) (1 : ℤ))) = 2 := by
  have hread : (biprod.fst : F.X ⟶ Z) ((biprod.inl : Z ⟶ F.X) (1 : ℤ)) = 1 := by
    simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
      congrArg (fun f => f (1 : ℤ)) (biprod.inl_fst (X := Z) (Y := Z))
  simpa only [finiteFilteredCoconeMap_eq_hom, hread, mul_one] using
    doubled_fst ((biprod.inl : Z ⟶ F.X) (1 : ℤ))

/-- The actual universal finite-colimit coefficient is nonzero. -/
theorem finite_colimit_doubled_ne_zero : finiteFilteredCoconeMap doubled ≠ 0 := by
  simpa only [finiteFilteredCoconeMap_eq_hom] using doubled_hom_ne_zero

/-- The original missing first coordinate remains absent from the colimit coefficient image. -/
theorem finite_colimit_doubled_not_epi : ¬ Epi (finiteFilteredCoconeMap doubled) := by
  simpa only [finiteFilteredCoconeMap_eq_hom] using doubled_hom_not_epi

end MathlibExtTest.IntegerFiniteGradedComparison
