/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NativeIntegerTwoTensorHomologyObstruction

/-!
# Actual natural tensor reduction has a nonzero original homology obstruction

The native right-unitor transformation and tensoringRight send the
original integer-to-ZMod-two unit map to the actual natural reduction
coefficient. Its original row homology map has zero source and a
nonzero target class. That class has no original homology lift, and
the actual native homology and cycle maps cannot be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace NativeIntegerTwoNaturalReductionHomology

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open NativeIntegerTwoTensorHomologyObstruction

/-- The original unit coefficient is the integer-to-ZMod-two map represented by the unit point. -/
def unitReduction : Z ⟶ T :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ T (1 : ZMod 2))

/-- Native tensoring and the original right unitor give the actual natural reduction coefficient. -/
def reductionCoefficient : 𝟭 C ⟶ H :=
  (rightUnitorNatIso C).inv ≫ (tensoringRight C).map unitReduction

/-- The original natural reduction acts on the actual integer short complex. -/
def reductionRowMap : originalRow ⟶ mappedRow :=
  originalRow.mapNatTrans reductionCoefficient

/-- The actual reduction homology map has zero original source. -/
theorem reduction_homologyMap_zero :
    ShortComplex.homologyMap reductionRowMap = 0 :=
  original_homology_isZero.eq_of_src _ _

/-- The actual natural reduction homology map is not epic. -/
theorem reduction_homologyMap_not_epi :
    ¬ Epi (ShortComplex.homologyMap reductionRowMap) := by
  intro h
  letI := h
  have hz : IsZero mappedRow.homology := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_epi (ShortComplex.homologyMap reductionRowMap)).mp
    rw [reduction_homologyMap_zero, Category.zero_comp, Category.comp_zero]
  exact originalTensorClass_ne_zero (hz.eq_of_tgt _ _)

/--
The original nonzero mapped tensor class has no lift through the actual reduction homology map.
-/
theorem originalTensorClass_has_no_original_homology_lift :
    ¬ ∃ q : T ⟶ originalRow.homology,
      q ≫ ShortComplex.homologyMap reductionRowMap = originalTensorClass := by
  rintro ⟨q, hq⟩
  have hq0 : q = 0 := original_homology_isZero.eq_of_tgt _ _
  have hzero : originalTensorClass = 0 := by
    rw [← hq, hq0, Category.zero_comp]
  exact originalTensorClass_ne_zero hzero

/-- The actual natural reduction homology map is not an isomorphism. -/
theorem reduction_homologyMap_not_isIso :
    ¬ IsIso (ShortComplex.homologyMap reductionRowMap) := by
  intro h
  letI := h
  exact reduction_homologyMap_not_epi (inferInstance : Epi _)

/-- The nonzero actual tensor cycle proves failure of the original cycle-isomorphism condition. -/
theorem reduction_cyclesMap_not_isIso :
    ¬ IsIso (ShortComplex.cyclesMap reductionRowMap) := by
  intro h
  letI := h
  have hzmap : ShortComplex.cyclesMap reductionRowMap = 0 :=
    original_cycles_isZero.eq_of_src _ _
  have hz : IsZero mappedRow.cycles := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_epi (ShortComplex.cyclesMap reductionRowMap)).mp
    rw [hzmap, Category.zero_comp, Category.comp_zero]
  have hc : originalTensorCycle = 0 := hz.eq_of_tgt _ _
  have hh : originalTensorClass = 0 := by
    rw [originalTensorClass, hc, Category.zero_comp]
  exact originalTensorClass_ne_zero hh

end NativeIntegerTwoNaturalReductionHomology
