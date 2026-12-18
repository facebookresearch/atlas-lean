/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdJointCoefficientMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original three-kernel intersection and three-image sum quotient charts

The actual third total inclusion reads original elements in all three
linear kernels. The total projection factors the original quotient by
all three ranges. Native universality and original subtype/quotient maps
earn both isomorphisms, with no supplied module-model outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vM

namespace CategoryTheory.Limits.JointEquations

variable {R : Type uR} [Ring R] {X Y Z T : ModuleCat.{vM} R}

/-- The actual three-kernel subtype retains the original common source module. -/
def iteratedThirdModuleSubtype (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    ModuleCat.of R ((b.hom.ker ⊓ c.hom.ker) ⊓ e.hom.ker) ⟶ X :=
  ModuleCat.ofHom ((b.hom.ker ⊓ c.hom.ker) ⊓ e.hom.ker).subtype

private theorem iteratedThirdModuleSubtype_first (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdModuleSubtype b c e ≫ b = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property.1.1

private theorem iteratedThirdModuleSubtype_second (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdModuleSubtype b c e ≫ c = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property.1.2

private theorem iteratedThirdModuleSubtype_third (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdModuleSubtype b c e ≫ e = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property.2

/-- Every actual third-kernel element has its original value in all three linear kernels. -/
def iteratedThirdModuleKernelReadout (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ⟶
      ModuleCat.of R ((b.hom.ker ⊓ c.hom.ker) ⊓ e.hom.ker) :=
  ModuleCat.ofHom ((iteratedThirdKernelι b c e).hom.codRestrict
    ((b.hom.ker ⊓ c.hom.ker) ⊓ e.hom.ker) (fun x => ⟨⟨
      congrArg (fun f : iteratedThirdKernel b c e ⟶ Y => f x)
        (iteratedThirdKernelι_first b c e),
      congrArg (fun f : iteratedThirdKernel b c e ⟶ Z => f x)
        (iteratedThirdKernelι_second b c e)⟩,
      congrArg (fun f : iteratedThirdKernel b c e ⟶ T => f x)
        (iteratedThirdKernelι_third b c e)⟩))

/-- The actual three-intersection readout keeps the original total inclusion. -/
@[reassoc (attr := simp)]
theorem iteratedThirdModuleKernelReadout_subtype
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdModuleKernelReadout b c e ≫ iteratedThirdModuleSubtype b c e =
      iteratedThirdKernelι b c e := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Native third-kernel universality earns the original three-intersection isomorphism. -/
def iteratedThirdModuleKernelIso (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ≅
      ModuleCat.of R ((b.hom.ker ⊓ c.hom.ker) ⊓ e.hom.ker) where
  hom := iteratedThirdModuleKernelReadout b c e
  inv := by
    exact iteratedThirdKernelLift b c e (iteratedThirdModuleSubtype b c e)
      (by exact iteratedThirdModuleSubtype_first b c e)
      (by exact iteratedThirdModuleSubtype_second b c e)
      (by exact iteratedThirdModuleSubtype_third b c e)
  hom_inv_id := by
    apply iteratedThirdKernel_hom_ext b c e
    rw [Category.assoc, iteratedThirdKernelLift_ι,
      iteratedThirdModuleKernelReadout_subtype, Category.id_comp]
  inv_hom_id := by
    letI : Mono (iteratedThirdModuleSubtype b c e) :=
      (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    apply (cancel_mono (iteratedThirdModuleSubtype b c e)).mp
    rw [Category.assoc, iteratedThirdModuleKernelReadout_subtype,
      iteratedThirdKernelLift_ι, Category.id_comp]

/-- The inverse three-intersection chart retains the actual original subtype value. -/
@[reassoc (attr := simp)]
theorem iteratedThirdModuleKernelIso_inv_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    (iteratedThirdModuleKernelIso b c e).inv ≫ iteratedThirdKernelι b c e =
      iteratedThirdModuleSubtype b c e := iteratedThirdKernelLift_ι _ _ _ _ _ _ _

/-- The original common target projects to its quotient by all three image ranges. -/
def iteratedThirdModuleRangeProjection (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    X ⟶ ModuleCat.of R (X ⧸ ((b.hom.range ⊔ c.hom.range) ⊔ e.hom.range)) :=
  ModuleCat.ofHom ((b.hom.range ⊔ c.hom.range) ⊔ e.hom.range).mkQ

private theorem first_iteratedThirdModuleRangeProjection
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) : b ≫ iteratedThirdModuleRangeProjection b c e = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact le_sup_left (le_sup_left (show b x ∈ b.hom.range from ⟨x, rfl⟩))

private theorem second_iteratedThirdModuleRangeProjection
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) : c ≫ iteratedThirdModuleRangeProjection b c e = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact le_sup_left (le_sup_right (show c x ∈ c.hom.range from ⟨x, rfl⟩))

private theorem third_iteratedThirdModuleRangeProjection
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) : e ≫ iteratedThirdModuleRangeProjection b c e = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact le_sup_right (show e x ∈ e.hom.range from ⟨x, rfl⟩)

private theorem iteratedThirdModuleRange_kernel
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    (b.hom.range ⊔ c.hom.range) ⊔ e.hom.range ≤ (iteratedThirdCokernelπ b c e).hom.ker := by
  apply sup_le
  · apply sup_le
    · rintro x ⟨y, rfl⟩
      exact congrArg (fun f : Y ⟶ iteratedThirdCokernel b c e => f y)
        (first_iteratedThirdCokernelπ b c e)
    · rintro x ⟨y, rfl⟩
      exact congrArg (fun f : Z ⟶ iteratedThirdCokernel b c e => f y)
        (second_iteratedThirdCokernelπ b c e)
  · rintro x ⟨y, rfl⟩
    exact congrArg (fun f : T ⟶ iteratedThirdCokernel b c e => f y)
      (third_iteratedThirdCokernelπ b c e)

/-- The original total projection descends through the actual quotient by all three ranges. -/
def iteratedThirdModuleRangeLift (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    ModuleCat.of R (X ⧸ ((b.hom.range ⊔ c.hom.range) ⊔ e.hom.range)) ⟶
      iteratedThirdCokernel b c e := by
  exact ModuleCat.ofHom (((b.hom.range ⊔ c.hom.range) ⊔ e.hom.range).liftQ
    (iteratedThirdCokernelπ b c e).hom (by exact iteratedThirdModuleRange_kernel b c e))

/-- The actual three-range quotient lift retains its original total-projection value. -/
@[reassoc (attr := simp)]
theorem iteratedThirdModuleRangeProjection_lift (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdModuleRangeProjection b c e ≫ iteratedThirdModuleRangeLift b c e =
      iteratedThirdCokernelπ b c e := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Original three-image universality earns the native quotient-by-range-sum isomorphism. -/
def iteratedThirdModuleCokernelIso (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernel b c e ≅
      ModuleCat.of R (X ⧸ ((b.hom.range ⊔ c.hom.range) ⊔ e.hom.range)) where
  hom := by
    exact iteratedThirdCokernelDesc b c e (iteratedThirdModuleRangeProjection b c e)
      (by exact first_iteratedThirdModuleRangeProjection b c e)
      (by exact second_iteratedThirdModuleRangeProjection b c e)
      (by exact third_iteratedThirdModuleRangeProjection b c e)
  inv := iteratedThirdModuleRangeLift b c e
  hom_inv_id := by
    apply iteratedThirdCokernel_hom_ext b c e
    rw [← Category.assoc, iteratedThirdCokernelπ_desc,
      iteratedThirdModuleRangeProjection_lift, Category.comp_id]
  inv_hom_id := by
    letI : Epi (iteratedThirdModuleRangeProjection b c e) :=
      (ModuleCat.epi_iff_surjective _).mpr
        ((b.hom.range ⊔ c.hom.range) ⊔ e.hom.range).mkQ_surjective
    apply (cancel_epi (iteratedThirdModuleRangeProjection b c e)).mp
    rw [← Category.assoc, iteratedThirdModuleRangeProjection_lift,
      iteratedThirdCokernelπ_desc, Category.comp_id]

end CategoryTheory.Limits.JointEquations
