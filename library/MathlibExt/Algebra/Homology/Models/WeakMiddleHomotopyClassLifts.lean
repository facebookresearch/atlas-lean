/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleHomotopySequenceExactness
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Actual native kernel-class lifts from original middle homotopies

For module-valued additive coefficients, the original reverse map of a weakly
middle-contracted sequence gives an explicit native homology preimage of every
class killed by the second homology map. The preimage is the actual homology
image of that original reverse cochain map, rather than a chosen existence witness.

Arbitrary coefficient transformations carry the kernel condition and the same
preimage formula. Two successive transformations retain their original order,
without exactness, faithfulness or invertibility assumptions on coefficients.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uR vM

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {R : Type uR} [Ring R]
  (S : ShortComplex (HomologicalComplex C c))
  (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
  (h : Homotopy (r ≫ S.f + S.g ≫ s) (𝟙 S.X₂))
  (F : C ⥤ ModuleCat.{vM} R) [F.Additive] (i : ι)

/-- An actual class killed by the second native coefficient-homology map has
the original reverse-map homology image as its explicit preimage under the
first map. The original middle chain homotopy proves this formula; no chosen
class lift, exact coefficient or expected homology model is supplied. -/
theorem weak_middle_kernel_class_lift
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map S.g) i x = 0) :
    homologyMap ((F.mapHomologicalComplex c).map S.f) i
      (homologyMap ((F.mapHomologicalComplex c).map r) i x) = x := by
  have hh := ConcreteCategory.congr_hom (weak_middle_homology_identity S r s h F i) x
  change homologyMap ((F.mapHomologicalComplex c).map S.f) i
      (homologyMap ((F.mapHomologicalComplex c).map r) i x) +
    homologyMap ((F.mapHomologicalComplex c).map s) i
      (homologyMap ((F.mapHomologicalComplex c).map S.g) i x) = x at hh
  simpa only [hx, map_zero, add_zero] using hh

section Coefficient

variable (G : C ⥤ ModuleCat.{vM} R) [G.Additive]

/-- An arbitrary coefficient transformation carries an actual native kernel
class to a kernel class for the second coefficient. Naturality on the original
second row map and preservation of zero by the component module morphism give
the result, without reflecting kernels or assuming coefficient exactness. -/
theorem kernel_class_coefficient_zero (τ : F ⟶ G)
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map S.g) i x = 0) :
    homologyMap ((G.mapHomologicalComplex c).map S.g) i
      (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x) = 0 := by
  have hh := congrArg (fun f => homologyMap f i)
    ((τ.mapHomologicalComplex c).naturality S.g)
  have square : homologyMap ((F.mapHomologicalComplex c).map S.g) i ≫
      homologyMap ((τ.mapHomologicalComplex c).app S.X₃) i =
    homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i ≫
      homologyMap ((G.mapHomologicalComplex c).map S.g) i := by
    simpa only [homologyMap_comp] using hh
  have value := ConcreteCategory.congr_hom square x
  simpa only [hx, map_zero] using value.symm

/-- The actual reverse-map class image commutes with an arbitrary coefficient
transformation. Both homology maps come from the original reverse cochain map;
the coefficient components act on the original vertex complexes, with no
invertibility or desired class-transport law assumed. -/
theorem reverse_class_coefficient_naturality (τ : F ⟶ G)
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i) :
    homologyMap ((G.mapHomologicalComplex c).map r) i
        (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x) =
      homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i
        (homologyMap ((F.mapHomologicalComplex c).map r) i x) := by
  have hh := congrArg (fun f => homologyMap f i)
    ((τ.mapHomologicalComplex c).naturality r)
  have square : homologyMap ((F.mapHomologicalComplex c).map r) i ≫
      homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i =
    homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i ≫
      homologyMap ((G.mapHomologicalComplex c).map r) i := by
    simpa only [homologyMap_comp] using hh
  exact (ConcreteCategory.congr_hom square x).symm

/-- The original explicit kernel-class preimage is carried to an actual
preimage under the second coefficient. Naturality retains the original reverse
map and the weak middle homotopy earns the lifting equation; no abstract class
choice or exact, faithful or invertible coefficient transformation is assumed. -/
theorem coefficient_kernel_class_lift (τ : F ⟶ G)
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map S.g) i x = 0) :
    homologyMap ((G.mapHomologicalComplex c).map S.f) i
      (homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i
        (homologyMap ((F.mapHomologicalComplex c).map r) i x)) =
      homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x := by
  rw [← reverse_class_coefficient_naturality S r F i G τ x]
  exact weak_middle_kernel_class_lift S r s h G i
    (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x)
    (kernel_class_coefficient_zero S F i G τ x hx)

section SuccessiveCoefficients

variable (H : C ⥤ ModuleCat.{vM} R) [H.Additive]

/-- Two successive coefficient transformations transport the same actual
reverse-map preimage in their stated order. The formula is the two original
reverse-map naturality squares, without a preferred class lift or coefficient
composition comparison Iso introduced as extra data. -/
theorem reverse_class_successive_coefficients (τ : F ⟶ G) (υ : G ⟶ H)
    (x : ((F.mapHomologicalComplex c).obj S.X₂).homology i) :
    homologyMap ((H.mapHomologicalComplex c).map r) i
      (homologyMap ((υ.mapHomologicalComplex c).app S.X₂) i
        (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x)) =
    homologyMap ((υ.mapHomologicalComplex c).app S.X₁) i
      (homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i
        (homologyMap ((F.mapHomologicalComplex c).map r) i x)) := by
  rw [reverse_class_coefficient_naturality S r G i H υ,
    reverse_class_coefficient_naturality S r F i G τ x]

end SuccessiveCoefficients
end Coefficient

end HomologicalComplex.NativeHomotopyModels
