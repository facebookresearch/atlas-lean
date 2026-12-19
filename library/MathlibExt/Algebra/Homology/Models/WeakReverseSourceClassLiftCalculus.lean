/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleHomotopyClassLifts

/-!
# Original reverse-map homotopies and actual kernel-class transport

A morphism of original short complexes need not commute strictly with chosen
reverse cochain maps. A supplied original homotopy of that reverse square earns
the actual coefficient-homology class square. Kernel conditions follow from the
original second row-map square, and a target middle homotopy gives a constructive
preimage of the transported class.

Forward-homotopic reverse-map choices give the same native class image. No
preferred class witness, coefficient exactness or expected comparison Iso is used.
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
  (rS : S.X₂ ⟶ S.X₁) (rT : T.X₂ ⟶ T.X₁)
  (a : S ⟶ T)
  (q : Homotopy (a.τ₂ ≫ rT) (rS ≫ a.τ₁))
  (F : C ⥤ ModuleCat.{vM} R) [F.Additive] (i : ι)

/-- A supplied original reverse source-square homotopy earns the actual
class transport equation. Additivity maps that homotopy and native homology
identifies its two original compositions, without a strict reverse square,
chosen class lift or coefficient-preservation assumption. -/
theorem weak_reverse_source_class_square
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i) :
    homologyMap ((F.mapHomologicalComplex c).map rT) i
      (homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i x) =
    homologyMap ((F.mapHomologicalComplex c).map a.τ₁) i
      (homologyMap ((F.mapHomologicalComplex c).map rS) i x) := by
  have hh := (F.mapHomotopy q).homologyMap_eq i
  have square : homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i ≫
      homologyMap ((F.mapHomologicalComplex c).map rT) i =
    homologyMap ((F.mapHomologicalComplex c).map rS) i ≫
      homologyMap ((F.mapHomologicalComplex c).map a.τ₁) i := by
    simpa only [Functor.map_comp, homologyMap_comp] using hh
  exact ConcreteCategory.congr_hom square x

/-- An actual original source morphism carries a kernel class to a target
kernel class. This uses its original second cochain-map square, with no
reverse-map compatibility, exact coefficient or faithful homology premise. -/
theorem original_source_kernel_class_zero
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map S.g) i x = 0) :
    homologyMap ((F.mapHomologicalComplex c).map T.g) i
      (homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i x) = 0 := by
  have hh := congrArg (fun z => homologyMap ((F.mapHomologicalComplex c).map z) i) a.comm₂₃
  have square : homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i ≫
      homologyMap ((F.mapHomologicalComplex c).map T.g) i =
    homologyMap ((F.mapHomologicalComplex c).map S.g) i ≫
      homologyMap ((F.mapHomologicalComplex c).map a.τ₃) i := by
    simpa only [Functor.map_comp, homologyMap_comp] using hh
  simpa only [hx, map_zero] using ConcreteCategory.congr_hom square x

/-- A target original middle homotopy and a weak reverse source square give
an explicit preimage of the transported kernel class. The preimage is the
actual source-first component applied to the original reverse-map class image;
no natural family of desired homology lifts is assumed. -/
theorem weak_reverse_source_kernel_class_lift
    (sT : T.X₃ ⟶ T.X₂) (hT : Homotopy (rT ≫ T.f + T.g ≫ sT) (𝟙 T.X₂))
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map S.g) i x = 0) :
    homologyMap ((F.mapHomologicalComplex c).map T.f) i
      (homologyMap ((F.mapHomologicalComplex c).map a.τ₁) i
        (homologyMap ((F.mapHomologicalComplex c).map rS) i x)) =
      homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i x := by
  rw [← weak_reverse_source_class_square S T rS rT a q F i x]
  exact weak_middle_kernel_class_lift T rT sT hT F i
    (homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i x)
    (original_source_kernel_class_zero S T a F i x hx)

section ReverseChoice

variable (rS' : S.X₂ ⟶ S.X₁)

/-- Homotopic original reverse-map choices give the same actual native
coefficient-homology class image. The supplied homotopy is of the original
cochain maps, so equality of desired class lifts or a preferred reverse choice
is not an outcome premise. -/
theorem reverse_choice_class_eq (choice : Homotopy rS rS')
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i) :
    homologyMap ((F.mapHomologicalComplex c).map rS) i x =
      homologyMap ((F.mapHomologicalComplex c).map rS') i x :=
  ConcreteCategory.congr_hom ((F.mapHomotopy choice).homologyMap_eq i) x

end ReverseChoice

end HomologicalComplex.NativeHomotopyModels
