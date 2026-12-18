/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleInterchange
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original common-kernel and joint-coinvariant module charts

For two actual commuting module operators, the double-kernel inclusion
identifies its original elements with the intersection of their kernels.
The double-cokernel projection identifies its original classes with the
quotient by the sum of their ranges. Both charts are earned from the two
original universal properties, rather than supplied as expected models.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vM

namespace CategoryTheory.Limits.CommutingOperators

variable {R : Type uR} [Ring R] (M : ModuleCat.{vM} R)
  (b c : M ⟶ M) (h : b ≫ c = c ≫ b)

/-- The actual common-kernel subtype retains the original module carrier. -/
def commonKernelSubtype : ModuleCat.of R (b.hom.ker ⊓ c.hom.ker) ⟶ M :=
  ModuleCat.ofHom (b.hom.ker ⊓ c.hom.ker).subtype

/-- The actual common-kernel subtype is killed by the first original operator. -/
private theorem commonKernelSubtype_first : commonKernelSubtype M b c ≫ b = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property.1

/-- It is killed independently by the second original operator. -/
private theorem commonKernelSubtype_second : commonKernelSubtype M b c ≫ c = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property.2

/-- The original total inclusion reads each actual double-kernel element in the common kernel. -/
def moduleDoubleKernelReadout :
    doubleKernel b c h ⟶ ModuleCat.of R (b.hom.ker ⊓ c.hom.ker) :=
  ModuleCat.ofHom ((doubleKernelι b c h).hom.codRestrict (b.hom.ker ⊓ c.hom.ker)
    (fun x => ⟨
      congrArg (fun f : doubleKernel b c h ⟶ M => f x)
        (doubleKernelι_comp_first b c h),
      congrArg (fun f : doubleKernel b c h ⟶ M => f x)
        (doubleKernelι_comp_second b c h)⟩))

/-- The common-kernel chart retains the actual original double-kernel inclusion. -/
@[reassoc (attr := simp)]
theorem moduleDoubleKernelReadout_subtype :
    moduleDoubleKernelReadout M b c h ≫ commonKernelSubtype M b c =
      doubleKernelι b c h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Native double-kernel universality earns the actual original intersection chart. -/
def moduleDoubleKernelIso :
    doubleKernel b c h ≅ ModuleCat.of R (b.hom.ker ⊓ c.hom.ker) where
  hom := moduleDoubleKernelReadout M b c h
  inv := doubleKernelLift b c h (commonKernelSubtype M b c)
    (commonKernelSubtype_first M b c) (commonKernelSubtype_second M b c)
  hom_inv_id := by
    apply doubleKernel_hom_ext b c h
    rw [Category.assoc, doubleKernelLift_ι, moduleDoubleKernelReadout_subtype,
      Category.id_comp]
  inv_hom_id := by
    letI : Mono (commonKernelSubtype M b c) :=
      (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    apply (cancel_mono (commonKernelSubtype M b c)).mp
    rw [Category.assoc, moduleDoubleKernelReadout_subtype, doubleKernelLift_ι,
      Category.id_comp]

/-- The earned intersection Iso has the original total-inclusion characteristic. -/
@[reassoc (attr := simp)]
theorem moduleDoubleKernelIso_hom_subtype :
    (moduleDoubleKernelIso M b c h).hom ≫ commonKernelSubtype M b c =
      doubleKernelι b c h :=
  moduleDoubleKernelReadout_subtype M b c h

/-- The inverse common-kernel chart has the original subtype value after total inclusion. -/
@[reassoc (attr := simp)]
theorem moduleDoubleKernelIso_inv_ι :
    (moduleDoubleKernelIso M b c h).inv ≫ doubleKernelι b c h =
      commonKernelSubtype M b c :=
  doubleKernelLift_ι _ _ _ _ _ _

/-- The actual joint-coinvariant projection uses the sum of the two original operator ranges. -/
def jointRangeProjection : M ⟶ ModuleCat.of R (M ⧸ (b.hom.range ⊔ c.hom.range)) :=
  ModuleCat.ofHom (b.hom.range ⊔ c.hom.range).mkQ

/-- The quotient by the actual joint range kills the first original operator. -/
private theorem first_jointRangeProjection : b ≫ jointRangeProjection M b c = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact le_sup_left (show b x ∈ b.hom.range from ⟨x, rfl⟩)

/-- It also kills the second original operator on the same quotient object. -/
private theorem second_jointRangeProjection : c ≫ jointRangeProjection M b c = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact le_sup_right (show c x ∈ c.hom.range from ⟨x, rfl⟩)

/-- Both original operator ranges belong to the actual total-projection kernel. -/
private theorem jointRange_projection_kernel :
    b.hom.range ⊔ c.hom.range ≤ (doubleCokernelπ b c h).hom.ker := by
  apply sup_le
  · rintro x ⟨y, rfl⟩
    exact congrArg (fun f : M ⟶ doubleCokernel b c h => f y)
      (first_comp_doubleCokernelπ b c h)
  · rintro x ⟨y, rfl⟩
    exact congrArg (fun f : M ⟶ doubleCokernel b c h => f y)
      (second_comp_doubleCokernelπ b c h)

/-- The original total projection lifts through the actual quotient by both operator ranges. -/
def moduleJointRangeLift :
    ModuleCat.of R (M ⧸ (b.hom.range ⊔ c.hom.range)) ⟶ doubleCokernel b c h :=
  ModuleCat.ofHom ((b.hom.range ⊔ c.hom.range).liftQ (doubleCokernelπ b c h).hom
    (jointRange_projection_kernel M b c h))

/-- The original quotient projection followed by the earned lift is the total projection. -/
@[reassoc (attr := simp)]
theorem jointRangeProjection_lift :
    jointRangeProjection M b c ≫ moduleJointRangeLift M b c h =
      doubleCokernelπ b c h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Native double-cokernel universality earns the original quotient-by-sum chart. -/
def moduleDoubleCokernelIso :
    doubleCokernel b c h ≅ ModuleCat.of R (M ⧸ (b.hom.range ⊔ c.hom.range)) where
  hom := doubleCokernelDesc b c h (jointRangeProjection M b c)
    (first_jointRangeProjection M b c) (second_jointRangeProjection M b c)
  inv := moduleJointRangeLift M b c h
  hom_inv_id := by
    apply doubleCokernel_hom_ext b c h
    rw [← Category.assoc, doubleCokernelπ_desc, jointRangeProjection_lift,
      Category.comp_id]
  inv_hom_id := by
    letI : Epi (jointRangeProjection M b c) :=
      (ModuleCat.epi_iff_surjective _).mpr (b.hom.range ⊔ c.hom.range).mkQ_surjective
    apply (cancel_epi (jointRangeProjection M b c)).mp
    rw [← Category.assoc, jointRangeProjection_lift, doubleCokernelπ_desc,
      Category.comp_id]

/-- The earned joint-coinvariant chart has the actual original projection characteristic. -/
@[reassoc (attr := simp)]
theorem moduleDoubleCokernelIso_π_hom :
    doubleCokernelπ b c h ≫ (moduleDoubleCokernelIso M b c h).hom =
      jointRangeProjection M b c :=
  doubleCokernelπ_desc _ _ _ _ _ _

/-- The inverse joint-coinvariant chart retains the original total projection. -/
@[reassoc (attr := simp)]
theorem jointRangeProjection_moduleDoubleCokernelIso_inv :
    jointRangeProjection M b c ≫ (moduleDoubleCokernelIso M b c h).inv =
      doubleCokernelπ b c h :=
  jointRangeProjection_lift M b c h

end CategoryTheory.Limits.CommutingOperators
