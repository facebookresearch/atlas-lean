/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.DefectFunctor

/-!
# Additivity of the actual projective-presentation defect functor

Native kernels map additively through the original relation components.
The sum of two actual presentation-row lifts is a lift of the sum of their
original object maps. Lift independence therefore gives additivity of the
constructed defect functor, without an additive choice of projective lifts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X Y : C} {P : ProjectivePresentation X} {Q : ProjectivePresentation Y}
  (F : C ⥤ D) [F.Additive]

/-- The native coefficient defect map is additive in actual presentation-row morphisms. -/
lemma leftDefectMap_add
    (α β : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f) :
    leftDefectMap F (α + β) = leftDefectMap F α + leftDefectMap F β := by
  apply (cancel_mono (kernel.ι (F.map (kernel.ι Q.f)))).mp
  simp only [leftDefectMap_inclusion, Preadditive.add_comp]
  change kernel.ι (F.map (kernel.ι P.f)) ≫ F.map (α.τ₁ + β.τ₁) =
    kernel.ι (F.map (kernel.ι P.f)) ≫ F.map α.τ₁ +
      kernel.ι (F.map (kernel.ι P.f)) ≫ F.map β.τ₁
  rw [Functor.map_add, Preadditive.comp_add]

/-- The actual zero presentation-row morphism gives the native zero defect map. -/
@[simp]
lemma leftDefectMap_zero :
    leftDefectMap F
      (0 : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f) = 0 := by
  apply (cancel_mono (kernel.ι (F.map (kernel.ι Q.f)))).mp
  simp only [leftDefectMap_inclusion, ShortComplex.zero_τ₁, Functor.map_zero,
    comp_zero, zero_comp]

variable (A : ∀ X : C, ProjectivePresentation X)

/-- The actual defect functor is additive although the chosen projective lifts need not be. -/
instance coefficientDefectFunctor_additive : (coefficientDefectFunctor A F).Additive where
  map_add {X Y} f g := by
    change leftDefectMap F (presentationRowMap (A X) (A Y) (f + g)) =
      leftDefectMap F (presentationRowMap (A X) (A Y) f) +
        leftDefectMap F (presentationRowMap (A X) (A Y) g)
    rw [← leftDefectMap_add]
    exact leftDefectMap_eq_of_base_eq (presentationRowMap (A X) (A Y) (f + g))
      (presentationRowMap (A X) (A Y) f + presentationRowMap (A X) (A Y) g) (by rfl) F

/-- Integer scalar maps are therefore respected by the actual defect functor. -/
lemma coefficientDefectFunctor_map_zsmul {X Y : C} (f : X ⟶ Y) (r : ℤ) :
    (coefficientDefectFunctor A F).map (r • f) =
      r • (coefficientDefectFunctor A F).map f :=
  (coefficientDefectFunctor A F).map_zsmul r f

end CategoryTheory.ProjectivePresentation
