/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackRing
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Constructor
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The kernel and coefficient action of base pullback

The kernel of E×_S S′→S′ has zero second coordinate. Its first coordinate identifies it
additively with the original kernel of E→S and hence with M. Multiplication by a pullback
element acts on that framing through f of its S′-coordinate, which is exactly the native
restriction-of-scalars action on M.

Products in the actual pullback kernel vanish. The public cotangent constructor therefore
gives its canonical S′-module action and the linear framing. Neither flatness nor
surjectivity of f, nor an S-algebra structure on E, is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
variable {M : ModuleCat.{u} ↥S}

/-- An original kernel element gives the literal pullback kernel pair $(i,0)$. -/
def basePullbackKernelLift (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) (i : ↥e.ker) :
    ↥(projectionKernel (e.basePullbackProj f)) := by
  have hi : e.proj.hom i.val = f.hom 0 := by
    rw [map_zero]
    exact RingHom.mem_ker.mp (e.ker_eq ▸ i.property)
  exact ⟨e.basePullbackMk f i.val 0 hi, rfl⟩

/-- The original kernel lift has its original value and zero new base coordinate. -/
@[simp]
theorem basePullbackKernelLift_val (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (i : ↥e.ker) : (e.basePullbackKernelLift f i).val.val = (i.val, 0) := rfl

/-- Every original kernel element is the first coordinate of an actual pullback kernel element. -/
theorem basePullbackKernelFst_surjective (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) : Function.Surjective (e.basePullbackKernelFst f) := by
  intro i
  exact ⟨e.basePullbackKernelLift f i, Subtype.ext rfl⟩

/-- The actual first-coordinate map identifies the two projection kernels additively. -/
def basePullbackKernelFstAddEquiv (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    ↥(projectionKernel (e.basePullbackProj f)) ≃+ ↥e.ker :=
  AddEquiv.ofBijective (e.basePullbackKernelFst f)
    ⟨e.basePullbackKernelFst_injective f, e.basePullbackKernelFst_surjective f⟩

/-- The additive kernel equivalence is the literal first-coordinate map. -/
@[simp]
theorem basePullbackKernelFstAddEquiv_apply (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (x : ↥(projectionKernel (e.basePullbackProj f))) :
    e.basePullbackKernelFstAddEquiv f x = e.basePullbackKernelFst f x := rfl

/-- Its inverse is the compatible pair with zero second coordinate. -/
@[simp]
theorem basePullbackKernelFstAddEquiv_symm_val (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (i : ↥e.ker) :
    ((e.basePullbackKernelFstAddEquiv f).symm i).val.val = (i.val, 0) := by
  have h : (e.basePullbackKernelFstAddEquiv f).symm i = e.basePullbackKernelLift f i := by
    apply (e.basePullbackKernelFstAddEquiv f).injective
    rw [AddEquiv.apply_symm_apply]
    change i = e.basePullbackKernelFst f (e.basePullbackKernelLift f i)
    exact Subtype.ext rfl
  rw [h, basePullbackKernelLift_val]

/-- Compose the original framing with the actual kernel coordinate equivalence. -/
def basePullbackKernelAddEquiv (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    ↥(projectionKernel (e.basePullbackProj f)) ≃+
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier := by
  letI := e.kerMod
  exact (e.basePullbackKernelFstAddEquiv f).trans e.kerIso.toAddEquiv

/-- The coefficient framing reads the original framing of the first kernel coordinate. -/
@[simp]
theorem basePullbackKernelAddEquiv_apply (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (x : ↥(projectionKernel (e.basePullbackProj f))) :
    e.basePullbackKernelAddEquiv f x = e.kerIso (e.basePullbackKernelFst f x) := rfl

/-- A coefficient lifts through the original inverse framing with zero new base coordinate. -/
@[simp]
theorem basePullbackKernelAddEquiv_symm_val (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (m : ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier) :
    ((e.basePullbackKernelAddEquiv f).symm m).val.val = ((e.kerIso.symm m).val, 0) := by
  change ((e.basePullbackKernelFstAddEquiv f).symm (e.kerIso.symm m)).val.val =
    ((e.kerIso.symm m).val, 0)
  exact e.basePullbackKernelFstAddEquiv_symm_val f (e.kerIso.symm m)

/-- The actual pullback projection has square-zero kernel. -/
theorem basePullbackKernel_sqZero (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    projectionKernel (e.basePullbackProj f) * projectionKernel (e.basePullbackProj f) = ⊥ := by
  apply le_antisymm ?_ bot_le
  refine Ideal.mul_le.mpr ?_
  intro x hx y hy
  exact Ideal.mem_bot.mpr (e.basePullbackKernel_mul_eq_zero f ⟨x, hx⟩ ⟨y, hy⟩)

/-- Multiplication on the actual framing is the native restricted coefficient action. -/
theorem basePullbackKernelAddEquiv_smul (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (a : ↥(e.basePullbackRing f))
    (x : ↥(projectionKernel (e.basePullbackProj f))) :
    e.basePullbackKernelAddEquiv f (a • x) =
      (e.basePullbackProj f).hom a • e.basePullbackKernelAddEquiv f x := by
  change (show M.carrier from e.kerIso (e.basePullbackKernelFst f (a • x))) =
    f.hom.toRingHom ((e.basePullbackProj f).hom a) •
      (show M.carrier from e.kerIso (e.basePullbackKernelFst f x))
  exact e.basePullbackKernel_frame_mul f a x

/-- The native cotangent action makes the actual coefficient framing S′-linear. -/
def basePullbackKernelLinearEquiv (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    letI := kernelModule (e.basePullbackProj f)
      (e.basePullbackProj_surjective f) (e.basePullbackKernel_sqZero f)
    ↥(projectionKernel (e.basePullbackProj f)) ≃ₗ[↥S']
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier :=
  kernelLinearEquivOfLiftCompatible
    (M := (ModuleCat.restrictScalars f.hom.toRingHom).obj M) (e.basePullbackProj f)
    (e.basePullbackProj_surjective f) (e.basePullbackKernel_sqZero f)
    (e.basePullbackKernelAddEquiv f) (e.basePullbackKernelAddEquiv_smul f)

/-- Every actual lift of an S′-scalar realizes the constructed kernel scalar action. -/
theorem basePullbackKernel_smul_eq_lift_mul (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) :
    letI := kernelModule (e.basePullbackProj f)
      (e.basePullbackProj_surjective f) (e.basePullbackKernel_sqZero f)
    ∀ (s : ↥S') (x : ↥(projectionKernel (e.basePullbackProj f)))
      (a : ↥(e.basePullbackRing f)), (e.basePullbackProj f).hom a = s →
        ((s • x : ↥(projectionKernel (e.basePullbackProj f))) :
          ↥(e.basePullbackRing f)) = a * x.val :=
  kernelModule_smul_eq_lift_mul (e.basePullbackProj f)
    (e.basePullbackProj_surjective f) (e.basePullbackKernel_sqZero f)

end CommAlgCat.FramedSquareZeroExtension
