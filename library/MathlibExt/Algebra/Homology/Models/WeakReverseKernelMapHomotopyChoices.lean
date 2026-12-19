/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleKernelCoefficientCompositionChoices

/-!
# Original homotopy choices of native source and coefficient kernel maps

Homotopic original middle source components give the same actual native
kernel-class source map. The same holds for original mapped-complex coefficient
components. Their kernel restrictions and reverse-map class lifts retain source
and coefficient interchange without assuming equality of desired homology maps.

All homotopy premises concern actual original cochain maps. No preferred
representative, exact coefficient or expected kernel comparison is used.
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
  (F G : C ⥤ ModuleCat.{vM} R) [F.Additive] [G.Additive] (i : ι)

/-- An original chain homotopy of the middle source components identifies
the two actual native kernel-class source maps. Additivity maps the homotopy,
and native homology proves equality before kernel restriction; no desired
kernel-map equality or preferred source representative is assumed. -/
theorem nativeKernelSourceMap_homotopy_choice (a a' : S ⟶ T)
    (choice : Homotopy a.τ₂ a'.τ₂) :
    nativeKernelSourceMap S T F i a = nativeKernelSourceMap S T F i a' := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom ((F.mapHomotopy choice).homologyMap_eq i) x.1

/-- Two original mapped-complex coefficient components that are homotopic
give the same actual native kernel-class map. The hypothesis is an original
chain homotopy at the middle complex, not an asserted equality of coefficient
homology or an expected kernel comparison. -/
theorem nativeKernelCoefficientMap_homotopy_choice (τ υ : F ⟶ G)
    (choice : Homotopy ((τ.mapHomologicalComplex c).app S.X₂)
      ((υ.mapHomologicalComplex c).app S.X₂)) :
    nativeKernelCoefficientMap S F i G τ = nativeKernelCoefficientMap S F i G υ := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (choice.homologyMap_eq i) x.1

/-- Source/coefficient kernel interchange is unchanged by a homotopic
original middle source component. Both native kernel maps are identified by
the original chain homotopy, with arbitrary additive coefficients and no
faithful or invertible transformation premise. -/
theorem nativeKernelSourceCoefficient_homotopy_choice (a a' : S ⟶ T)
    (choice : Homotopy a.τ₂ a'.τ₂) (τ : F ⟶ G) :
    (nativeKernelSourceMap S T G i a').comp (nativeKernelCoefficientMap S F i G τ) =
      (nativeKernelCoefficientMap T F i G τ).comp (nativeKernelSourceMap S T F i a) := by
  rw [← nativeKernelSourceMap_homotopy_choice S T G i a a' choice]
  exact nativeKernelSourceCoefficient_square S T F i G a τ

/-- The actual reverse-map class lift composed with a native source kernel
map is independent of an original homotopic middle source choice. This is
equality of actual native restrictions, without a preferred source class or
an assumed outcome lift comparison. -/
theorem nativeKernelClassLift_source_homotopy_choice
    (rT : T.X₂ ⟶ T.X₁) (a a' : S ⟶ T) (choice : Homotopy a.τ₂ a'.τ₂) :
    (nativeKernelClassLift T rT F i).comp (nativeKernelSourceMap S T F i a) =
      (nativeKernelClassLift T rT F i).comp (nativeKernelSourceMap S T F i a') := by
  rw [nativeKernelSourceMap_homotopy_choice S T F i a a' choice]

/-- The original reverse-map lift is independent of a homotopic coefficient
component at the original middle complex. The native kernel-class coefficient
maps agree by chain homotopy invariance, with no exactness or desired homology
lift equality in the premises. -/
theorem nativeKernelClassLift_coefficient_homotopy_choice
    (rS : S.X₂ ⟶ S.X₁) (τ υ : F ⟶ G)
    (choice : Homotopy ((τ.mapHomologicalComplex c).app S.X₂)
      ((υ.mapHomologicalComplex c).app S.X₂)) :
    (nativeKernelClassLift S rS G i).comp (nativeKernelCoefficientMap S F i G τ) =
      (nativeKernelClassLift S rS G i).comp (nativeKernelCoefficientMap S F i G υ) := by
  rw [nativeKernelCoefficientMap_homotopy_choice S F G i τ υ choice]

end HomologicalComplex.NativeHomotopyModels
