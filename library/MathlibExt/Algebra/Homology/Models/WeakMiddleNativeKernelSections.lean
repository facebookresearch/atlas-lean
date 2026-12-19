/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleHomotopyClassLifts
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual linear sections of native image-homology kernel maps

The original reverse cochain map of a weakly middle-contracted sequence restricts
to an actual linear map on the native second-homology-map kernel. The original
middle chain homotopy proves that this is a section of the existing native
ShortComplex.moduleCatToCycles map.

The source category need only be preadditive. Linearity comes from native module
morphisms in the coefficient target; the coefficient need not preserve exactness
or carry an additional scalar-linearity assumption.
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
  (r : S.X₂ ⟶ S.X₁)
  (F : C ⥤ ModuleCat.{vM} R) [F.Additive] (i : ι)

/-- The native second-map kernel is the actual kernel submodule of the
coefficient-image homology map. It is defined from the original second cochain
map, with no expected kernel identification or abstract homology model. -/
abbrev imageKernelClassModule :=
  LinearMap.ker (homologyMap ((F.mapHomologicalComplex c).map S.g) i).hom

/-- The original reverse-map homology image restricts to an actual linear
kernel-class lift. Native module-map linearity and the kernel subtype give the
map, without choosing class representatives or assuming exact coefficients. -/
def nativeKernelClassLift :
    imageKernelClassModule S F i →ₗ[R] ((F.mapHomologicalComplex c).obj S.X₁).homology i :=
  (homologyMap ((F.mapHomologicalComplex c).map r) i).hom.comp
    (imageKernelClassModule S F i).subtype

/-- The actual linear kernel-class lift evaluates to the original reverse
cochain-map homology image on the kernel's original underlying class. This is
the concrete producer of the lift, not a chosen section or outcome map. -/
theorem nativeKernelClassLift_apply (x : imageKernelClassModule S F i) :
    nativeKernelClassLift S r F i x =
      homologyMap ((F.mapHomologicalComplex c).map r) i x.1 := rfl

section OriginalMiddleHomotopy

variable (s : S.X₃ ⟶ S.X₂)
  (h : Homotopy (r ≫ S.f + S.g ≫ s) (𝟙 S.X₂))

/-- The original middle chain homotopy makes the actual kernel-class lift
a linear section of the native first-map-to-cycles map. The original reverse
cochain map supplies the section; no expected splitting or exact coefficient
class is assumed. -/
theorem nativeKernelClassLift_section :
    ((S.map (F.mapHomologicalComplex c ⋙ homologyFunctor (ModuleCat.{vM} R) c i)).moduleCatToCycles).comp
      (nativeKernelClassLift S r F i) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact weak_middle_kernel_class_lift S r s h F i x.1 x.2

/-- Native first-map homology applied to the actual linear lift recovers the
original kernel class. This is the underlying class characteristic of the
native section, earned from the original middle homotopy at the given degree. -/
theorem nativeKernelClassLift_first_map (x : imageKernelClassModule S F i) :
    homologyMap ((F.mapHomologicalComplex c).map S.f) i
      (nativeKernelClassLift S r F i x) = x.1 :=
  weak_middle_kernel_class_lift S r s h F i x.1 x.2

end OriginalMiddleHomotopy

/-- The actual linear kernel-class lift preserves addition of original
kernel classes. Linearity is native in the module-valued homology target and
does not impose scalar linearity on the original coefficient functor. -/
theorem nativeKernelClassLift_add (x y : imageKernelClassModule S F i) :
    nativeKernelClassLift S r F i (x + y) =
      nativeKernelClassLift S r F i x + nativeKernelClassLift S r F i y :=
  (nativeKernelClassLift S r F i).map_add x y

/-- The same actual kernel-class lift preserves the target ring's scalar
action. This follows from its native module-map definition, with no additional
scalar-action or preferred-lift hypothesis on the source category. -/
theorem nativeKernelClassLift_smul (a : R) (x : imageKernelClassModule S F i) :
    nativeKernelClassLift S r F i (a • x) = a • nativeKernelClassLift S r F i x :=
  (nativeKernelClassLift S r F i).map_smul a x

end HomologicalComplex.NativeHomotopyModels
