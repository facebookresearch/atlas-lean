/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakReverseSourceClassLiftCalculus

/-!
# Mixed coefficient/source transport of actual weak reverse-map class lifts

An arbitrary coefficient transformation and a weak original reverse source
square give the actual mixed class rectangle. Original source maps carry the
coefficient-transformed kernel condition, and a target original middle
homotopy gives the corresponding explicit preimage.

The coefficient transformation may be noninvertible, and the reverse source
square may commute only up to an original chain homotopy. No exact coefficient,
preferred lift or expected homology comparison is introduced.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uR vM

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {R : Type uR} [Ring R]
  (S T : ShortComplex (HomologicalComplex C c))
  (rS : S.X₂ ⟶ S.X₁) (rT : T.X₂ ⟶ T.X₁) (a : S ⟶ T)
  (q : Homotopy (a.τ₂ ≫ rT) (rS ≫ a.τ₁))
  (F G : C ⥤ ModuleCat.{vM} R) [F.Additive] [G.Additive] (i : ι)

/-- The arbitrary coefficient transformation precedes the second
coefficient's original source map in the mixed reverse-class square. The
original reverse source homotopy and original reverse-map naturality earn the
formula, without a strict square or invertible coefficient component. -/
theorem weak_reverse_mixed_coefficient_square (τ : F ⟶ G)
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i) :
    homologyMap ((G.mapHomologicalComplex c).map rT) i
      (homologyMap ((G.mapHomologicalComplex c).map a.τ₂) i
        (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x)) =
    homologyMap ((G.mapHomologicalComplex c).map a.τ₁) i
      (homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i
        (homologyMap ((F.mapHomologicalComplex c).map rS) i x)) := by
  rw [weak_reverse_source_class_square S T rS rT a q G i]
  rw [reverse_class_coefficient_naturality S rS F i G τ x]

/-- The original source morphism transports the coefficient-transformed
kernel class to the target kernel. Its original second row-map square and
coefficient naturality supply the result; neither a reverse square nor a
kernel-preservation assumption on the coefficient is required. -/
theorem mixed_original_source_kernel_zero (τ : F ⟶ G)
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map S.g) i x = 0) :
    homologyMap ((G.mapHomologicalComplex c).map T.g) i
      (homologyMap ((G.mapHomologicalComplex c).map a.τ₂) i
        (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x)) = 0 :=
  original_source_kernel_class_zero S T a G i
    (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x)
    (kernel_class_coefficient_zero S F i G τ x hx)

/-- The weak original reverse square and target middle chain homotopy give
the actual mixed coefficient/source class lift. Its preimage is the second
coefficient's original first source map applied to the coefficient-transformed
original reverse-map image, with no desired lift or exactness premise. -/
theorem weak_reverse_mixed_kernel_class_lift (τ : F ⟶ G)
    (sT : T.X₃ ⟶ T.X₂) (hT : Homotopy (rT ≫ T.f + T.g ≫ sT) (𝟙 T.X₂))
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map S.g) i x = 0) :
    homologyMap ((G.mapHomologicalComplex c).map T.f) i
      (homologyMap ((G.mapHomologicalComplex c).map a.τ₁) i
        (homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i
          (homologyMap ((F.mapHomologicalComplex c).map rS) i x))) =
    homologyMap ((G.mapHomologicalComplex c).map a.τ₂) i
      (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x) := by
  rw [← reverse_class_coefficient_naturality S rS F i G τ x]
  exact weak_reverse_source_kernel_class_lift S T rS rT a q G i sT hT
    (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x)
    (kernel_class_coefficient_zero S F i G τ x hx)

section SuccessiveCoefficients

variable (H : C ⥤ ModuleCat.{vM} R) [H.Additive]

/-- Two arbitrary coefficient transformations retain their original order
before source transport and the actual reverse-map lift. Native original-map
naturality proves the mixed class equation, without a coefficient-composition
comparison Iso or expected final source square as extra data. -/
theorem weak_reverse_two_coefficient_square (τ : F ⟶ G) (υ : G ⟶ H)
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i) :
    homologyMap ((H.mapHomologicalComplex c).map rT) i
      (homologyMap ((H.mapHomologicalComplex c).map a.τ₂) i
        (homologyMap ((υ.mapHomologicalComplex c).app S.X₂) i
          (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x))) =
    homologyMap ((H.mapHomologicalComplex c).map a.τ₁) i
      (homologyMap ((υ.mapHomologicalComplex c).app S.X₁) i
        (homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i
          (homologyMap ((F.mapHomologicalComplex c).map rS) i x))) := by
  rw [weak_reverse_source_class_square S T rS rT a q H i]
  rw [reverse_class_successive_coefficients S rS F i G H τ υ x]

end SuccessiveCoefficients

end HomologicalComplex.NativeHomotopyModels
