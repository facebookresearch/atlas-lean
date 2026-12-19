/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.Coefficients

/-!
# Coefficient-unit transport of the realized representative obstruction

The coefficient-unit mixed map becomes its original object map under the
actual coefficient model comparison. Naturality of the representative
coimage chart identifies the induced obstruction transport with the native
coimage map. Its vanishing is equivalent to killing the original
endomorphism after the coefficient unit, without any flatness or exactness
hypothesis on the coefficient functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex.EndomorphismRealization

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism is killed by the coimage quotient exactly when it is killed by
its original endomorphism. -/
lemma comp_coimage_π_eq_zero_iff {U V : C} (d : V ⟶ V) (p : U ⟶ V) :
    p ≫ Abelian.coimage.π d = 0 ↔ p ≫ d = 0 := by
  constructor
  · intro h
    rw [← Abelian.coimage.fac d, ← Category.assoc, h, zero_comp]
  · intro h
    change p ≫ cokernel.π (kernel.ι d) = 0
    rw [← kernel.lift_ι d p h, Category.assoc, cokernel.condition, comp_zero]

/-- The actual object map of the coefficient unit induces the coimage map. -/
def coimageUnitMap (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F)
    (V : C) (d : V ⟶ V) : Abelian.coimage d ⟶ Abelian.coimage (F.map d) :=
  coimageMap (η.app V) (unit_square F η V d)

/-- The unit coimage map preserves the two original quotient projections. -/
@[reassoc]
lemma coimageUnitMap_π (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F)
    (V : C) (d : V ⟶ V) :
    Abelian.coimage.π d ≫ coimageUnitMap F η V d =
      η.app V ≫ Abelian.coimage.π (F.map d) :=
  coimageMap_π (η.app V) (unit_square F η V d)

/-- Vanishing of the unit coimage map is exactly the original operator-killing condition. -/
lemma coimageUnitMap_eq_zero_iff (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F)
    (V : C) (d : V ⟶ V) :
    coimageUnitMap F η V d = 0 ↔ d ≫ η.app V = 0 := by
  rw [← cancel_epi (Abelian.coimage.π d), coimageUnitMap_π, comp_zero,
    comp_coimage_π_eq_zero_iff, ← unit_square F η V d]

/-- The coefficient-image representative defect has its actual coimage chart. -/
def coefficientDefectCoimageIso (F : C ⥤ C) [F.Additive] (V : C) (d : V ⟶ V) :
    closedRepresentativeDefect (F.mapMixedComplex.obj (mixed V d)) 0 ≅
      Abelian.coimage (F.map d) :=
  (closedRepresentativeDefectFunctor C 0).mapIso (coefficientIso F V d) ≪≫
    defectCoimageIso (F.obj V) (F.map d)

/-- The coefficient defect chart is the actual mixed comparison followed by the coimage chart. -/
lemma coefficientDefectCoimageIso_hom (F : C ⥤ C) [F.Additive]
    (V : C) (d : V ⟶ V) :
    (coefficientDefectCoimageIso F V d).hom =
      closedRepresentativeDefectMap (coefficientIso F V d).hom 0 ≫
        (defectCoimageIso (F.obj V) (F.map d)).hom :=
  rfl

/-- Unit transport of the original representative obstruction is the actual coimage unit map. -/
lemma coefficientUnitDefectMap_coimage (F : C ⥤ C) [F.Additive]
    (η : 𝟭 C ⟶ F) (V : C) (d : V ⟶ V) :
    coefficientUnitDefectMap F η (mixed V d) 0 ≫
        (coefficientDefectCoimageIso F V d).hom =
      (defectCoimageIso V d).hom ≫ coimageUnitMap F η V d := by
  rw [coefficientDefectCoimageIso_hom]
  unfold coefficientUnitDefectMap coimageUnitMap
  rw [← Category.assoc, ← closedRepresentativeDefectMap_comp,
    coefficientUnitMixedMap_model]
  exact defectCoimageIso_naturality (η.app V) (unit_square F η V d)

/-- Vanishing of unit transport is equivalent to vanishing of its actual coimage map. -/
lemma coefficientUnitDefectMap_eq_zero_iff_coimage (F : C ⥤ C) [F.Additive]
    (η : 𝟭 C ⟶ F) (V : C) (d : V ⟶ V) :
    coefficientUnitDefectMap F η (mixed V d) 0 = 0 ↔ coimageUnitMap F η V d = 0 := by
  constructor
  · intro h
    have k := congrArg
      (fun f => f ≫ (coefficientDefectCoimageIso F V d).hom) h
    rw [coefficientUnitDefectMap_coimage, zero_comp] at k
    exact (cancel_epi (defectCoimageIso V d).hom).mp (k.trans comp_zero.symm)
  · intro h
    apply (cancel_mono (coefficientDefectCoimageIso F V d).hom).1
    rw [coefficientUnitDefectMap_coimage, h, comp_zero, zero_comp]

/-- The actual coefficient-unit obstruction vanishes exactly when the unit kills the
original endomorphism. -/
lemma coefficientUnitDefectMap_eq_zero_iff_operator (F : C ⥤ C) [F.Additive]
    (η : 𝟭 C ⟶ F) (V : C) (d : V ⟶ V) :
    coefficientUnitDefectMap F η (mixed V d) 0 = 0 ↔ d ≫ η.app V = 0 :=
  (coefficientUnitDefectMap_eq_zero_iff_coimage F η V d).trans
    (coimageUnitMap_eq_zero_iff F η V d)

/-- The original representative cokernel projection becomes the coimage quotient before
and after transport by the unit. -/
@[reassoc]
lemma coefficientUnitDefectMap_projection (F : C ⥤ C) [F.Additive]
    (η : 𝟭 C ⟶ F) (V : C) (d : V ⟶ V) :
    cokernel.π (jointToHomologyBKernel (mixed V d) 0) ≫
        coefficientUnitDefectMap F η (mixed V d) 0 ≫
        (coefficientDefectCoimageIso F V d).hom =
      (homologyBKernelZeroIso V d).hom ≫ η.app V ≫
        Abelian.coimage.π (F.map d) := by
  rw [coefficientUnitDefectMap_coimage, ← Category.assoc, defectCoimageIso_π,
    Category.assoc, coimageUnitMap_π]

end MixedComplex.EndomorphismRealization
