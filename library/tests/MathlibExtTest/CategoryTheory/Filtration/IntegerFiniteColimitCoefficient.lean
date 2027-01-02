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

theorem integerColimitTopIsIso : IsIso (F.filtration.ι.app (Fin.last 2)) := by
  change IsIso ((SplitBiproduct.filteredObject Z Z).filtration.ι.app (2 : Fin 3))
  exact SplitBiproduct.top_isIso Z Z

/-- The original first-unit vector has the same literal coordinate after colimit descent. -/
theorem finite_colimit_doubled_first_unit_read :
    (biprod.fst : F.X ⟶ Z)
      (finiteFilteredCoconeMap doubled (hF := integerColimitTopIsIso) ((biprod.inl : Z ⟶ F.X) (1 : ℤ))) = 2 := by
  let ι : Z ⟶ F.X := biprod.inl
  let π : F.X ⟶ Z := biprod.fst
  have hι : ι ≫ π = 𝟙 Z := biprod.inl_fst (X := Z) (Y := Z)
  have hread : π.hom (ι.hom (1 : ℤ)) = (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) hι
  rw [finiteFilteredCoconeMap_eq_hom doubled (hF := integerColimitTopIsIso)]
  change π.hom (doubled.hom.hom (ι.hom (1 : ℤ))) = (2 : ℤ)
  have hdouble : π.hom (doubled.hom.hom (ι.hom (1 : ℤ))) =
      (2 : ℤ) * π.hom (ι.hom (1 : ℤ)) := doubled_fst (ι.hom (1 : ℤ))
  exact hdouble.trans (by rw [hread, mul_one])

/-- The actual universal finite-colimit coefficient is nonzero. -/
theorem finite_colimit_doubled_ne_zero : finiteFilteredCoconeMap doubled (hF := integerColimitTopIsIso) ≠ 0 := by
  simpa only [finiteFilteredCoconeMap_eq_hom doubled (hF := integerColimitTopIsIso)] using doubled_hom_ne_zero

/-- The original missing first coordinate remains absent from the colimit coefficient image. -/
theorem finite_colimit_doubled_not_epi : ¬ Epi (finiteFilteredCoconeMap doubled (hF := integerColimitTopIsIso)) := by
  simpa only [finiteFilteredCoconeMap_eq_hom doubled (hF := integerColimitTopIsIso)] using doubled_hom_not_epi

end MathlibExtTest.IntegerFiniteGradedComparison
