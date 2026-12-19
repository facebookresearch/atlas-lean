/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleKernelSourceCoefficientMaps

/-!
# Arbitrarily indexed actual native kernel source and coefficient maps

An arbitrary category indexes original short complexes of complexes. Original
natural source transformations induce actual kernel-class maps whose indexing
naturality follows from native source-map composition. Original reverse-map
squares may commute up to supplied pointwise chain homotopies.

The native kernel lifts and arbitrary coefficient maps retain their original
source/index order, without a preferred family of kernel witnesses, exact
coefficient or expected natural comparison Iso.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uJ vJ uι uC vC uR vM

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {J : Type uJ} [Category.{vJ} J] {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {R : Type uR} [Ring R]
  (S T : J ⥤ ShortComplex (HomologicalComplex C c)) (a : S ⟶ T)
  (F : C ⥤ ModuleCat.{vM} R) [F.Additive] (i : ι)

/-- Original natural source transformations give indexing-natural native
kernel-class maps. Actual source-map composition and the original naturality
square prove the linear-map equality; no kernel diagram comparison or desired
lift-naturality premise is supplied. -/
theorem indexed_nativeKernelSourceMap_naturality {j j' : J} (f : j ⟶ j') :
    (nativeKernelSourceMap (T.obj j) (T.obj j') F i (T.map f)).comp
        (nativeKernelSourceMap (S.obj j) (T.obj j) F i (a.app j)) =
      (nativeKernelSourceMap (S.obj j') (T.obj j') F i (a.app j')).comp
        (nativeKernelSourceMap (S.obj j) (S.obj j') F i (S.map f)) := by
  rw [nativeKernelSourceMap_comp, nativeKernelSourceMap_comp]
  exact congrArg (nativeKernelSourceMap (S.obj j) (T.obj j') F i) (a.naturality f).symm

section OriginalReverseMaps

variable
  (rS : S ⋙ (ShortComplex.π₂ : ShortComplex (HomologicalComplex C c) ⥤ _) ⟶ S ⋙ ShortComplex.π₁)
  (rT : T ⋙ (ShortComplex.π₂ : ShortComplex (HomologicalComplex C c) ⥤ _) ⟶ T ⋙ ShortComplex.π₁)
  (q : ∀ j, Homotopy ((a.app j).τ₂ ≫ rT.app j) (rS.app j ≫ (a.app j).τ₁))

/-- Pointwise original reverse-source homotopies earn the native linear
kernel-lift source square at every index. The reverse maps and source components
are actual original cochain transformations, with no strict reverse square,
exact coefficient or preferred family of class lifts assumed. -/
theorem indexed_nativeKernelClassLift_source_square (j : J) :
    (nativeKernelClassLift (T.obj j) (rT.app j) F i).comp
        (nativeKernelSourceMap (S.obj j) (T.obj j) F i (a.app j)) =
      (homologyMap ((F.mapHomologicalComplex c).map (a.app j).τ₁) i).hom.comp
        (nativeKernelClassLift (S.obj j) (rS.app j) F i) :=
  nativeKernelClassLift_source_square (S.obj j) (T.obj j) F i
    (rS.app j) (rT.app j) (a.app j) (q j)

end OriginalReverseMaps

section Coefficient

variable (G : C ⥤ ModuleCat.{vM} R) [G.Additive]

/-- The actual native coefficient and source kernel maps commute at each
original index. Native original middle-component naturality proves the square,
without an exact, faithful or invertible coefficient transformation. -/
theorem indexed_nativeKernelSourceCoefficient_square (τ : F ⟶ G) (j : J) :
    (nativeKernelSourceMap (S.obj j) (T.obj j) G i (a.app j)).comp
        (nativeKernelCoefficientMap (S.obj j) F i G τ) =
      (nativeKernelCoefficientMap (T.obj j) F i G τ).comp
        (nativeKernelSourceMap (S.obj j) (T.obj j) F i (a.app j)) :=
  nativeKernelSourceCoefficient_square (S.obj j) (T.obj j) F i G (a.app j) τ

/-- Successive original indexing arrows retain their source order on
actual native kernel classes. The source functor and native kernel-source
composition law give the equality, with no assumed indexing comparison Iso
or family of chosen kernel representatives. -/
theorem indexed_nativeKernelSourceMap_comp {j j' j'' : J}
    (f : j ⟶ j') (g : j' ⟶ j'') :
    (nativeKernelSourceMap (S.obj j') (S.obj j'') F i (S.map g)).comp
        (nativeKernelSourceMap (S.obj j) (S.obj j') F i (S.map f)) =
      nativeKernelSourceMap (S.obj j) (S.obj j'') F i (S.map (f ≫ g)) := by
  rw [nativeKernelSourceMap_comp, S.map_comp]

end Coefficient

end HomologicalComplex.NativeHomotopyModels
