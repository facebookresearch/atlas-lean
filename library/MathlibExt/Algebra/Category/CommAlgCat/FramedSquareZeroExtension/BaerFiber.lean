/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua, Avocado
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Fibres and kernel coordinates for Baer addition

The fibre algebra consists of pairs with equal projection to the base.
Its kernel is identified with the product of the two fixed coefficient
modules. Addition of these coordinates is linear for the construction-local
scalar action, which is proved to agree with multiplication by lifts.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-- The literal algebra fiber of two framed extensions, consisting of pairs
with the same image in the base algebra. -/
noncomputable def FramedSquareZeroExtension.baerFiber {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e₁ e₂ : FramedSquareZeroExtension S M) :
    Subalgebra k (↥e₁.E × ↥e₂.E) :=
  AlgHom.equalizer
    (e₁.proj.hom.comp (AlgHom.fst k ↥e₁.E ↥e₂.E))
    (e₂.proj.hom.comp (AlgHom.snd k ↥e₁.E ↥e₂.E))

/-- Membership in the fiber is equality of the two projections. -/
@[simp]
theorem FramedSquareZeroExtension.mem_baerFiber {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥e₁.E × ↥e₂.E) :
    x ∈ e₁.baerFiber e₂ ↔ e₁.proj.hom x.1 = e₂.proj.hom x.2 :=
  Iff.rfl

/-- The common projection from the binary algebra fiber to its base. -/
noncomputable def FramedSquareZeroExtension.baerFiberProj {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e₁ e₂ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerFiber e₂) →ₐ[k] ↥S :=
  (e₁.proj.hom.comp (AlgHom.fst k ↥e₁.E ↥e₂.E)).comp
    (e₁.baerFiber e₂).val

/-- The fiber projection evaluates through the first extension. -/
@[simp]
theorem FramedSquareZeroExtension.baerFiberProj_apply {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(e₁.baerFiber e₂)) :
    e₁.baerFiberProj e₂ x = e₁.proj.hom x.val.1 :=
  rfl

/-- Its second projection has the same value. -/
theorem FramedSquareZeroExtension.baerFiberProj_eq_second {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(e₁.baerFiber e₂)) :
    e₁.baerFiberProj e₂ x = e₂.proj.hom x.val.2 :=
  x.property

/-- A pair of independently chosen lifts proves that the common projection
from the fiber is surjective. -/
theorem FramedSquareZeroExtension.baerFiberProj_surjective {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e₁ e₂ : FramedSquareZeroExtension S M) :
    Function.Surjective (e₁.baerFiberProj e₂) := by
  intro s
  obtain ⟨x₁, hx₁⟩ := e₁.proj_surj s
  obtain ⟨x₂, hx₂⟩ := e₂.proj_surj s
  refine ⟨⟨(x₁, x₂), ?_⟩, hx₁⟩
  exact hx₁.trans hx₂.symm

/-- A kernel pair has its first coordinate in the first framed kernel. -/
theorem FramedSquareZeroExtension.baerFiberKernel_fst_mem {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    x.val.val.1 ∈ e₁.ker := by
  rw [e₁.ker_eq, RingHom.mem_ker]
  exact x.property

/-- A kernel pair has its second coordinate in the second framed kernel. -/
theorem FramedSquareZeroExtension.baerFiberKernel_snd_mem {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    x.val.val.2 ∈ e₂.ker := by
  rw [e₂.ker_eq, RingHom.mem_ker]
  exact x.val.property.symm.trans x.property

/-- The kernel of the binary fiber projection is the product of the two
framed kernels, expressed in the fixed coefficient module. -/
noncomputable def FramedSquareZeroExtension.baerFiberKernelAddEquiv
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) ≃+
      (M.carrier × M.carrier) where
  toFun x :=
    (e₁.kerIso ⟨x.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ x⟩,
      e₂.kerIso ⟨x.val.val.2, FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ x⟩)
  invFun m := by
    let x₁ := e₁.kerIso.symm m.1
    let x₂ := e₂.kerIso.symm m.2
    have hx₁ : e₁.proj.hom x₁.val = 0 := by
      have h : x₁.val ∈ RingHom.ker e₁.proj.hom.toRingHom := by
        rw [← e₁.ker_eq]
        exact x₁.property
      exact RingHom.mem_ker.mp h
    have hx₂ : e₂.proj.hom x₂.val = 0 := by
      have h : x₂.val ∈ RingHom.ker e₂.proj.hom.toRingHom := by
        rw [← e₂.ker_eq]
        exact x₂.property
      exact RingHom.mem_ker.mp h
    exact ⟨⟨(x₁.val, x₂.val), hx₁.trans hx₂.symm⟩, hx₁⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (e₁.kerIso.symm_apply_apply
        ⟨x.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ x⟩)
    · exact congrArg Subtype.val (e₂.kerIso.symm_apply_apply
        ⟨x.val.val.2, FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ x⟩)
  right_inv m := by
    apply Prod.ext
    · exact e₁.kerIso.apply_symm_apply m.1
    · exact e₂.kerIso.apply_symm_apply m.2
  map_add' x y := by
    apply Prod.ext
    · exact e₁.kerIso.map_add
        ⟨x.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ x⟩
        ⟨y.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ y⟩
    · exact e₂.kerIso.map_add
        ⟨x.val.val.2, FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ x⟩
        ⟨y.val.val.2, FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ y⟩

/-- The construction-local scalar transport makes the framed kernel
coordinates an `S`-linear equivalence. No global module instance is installed. -/
noncomputable def FramedSquareZeroExtension.baerFiberKernelLinearEquiv
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    letI := (e₁.baerFiberKernelAddEquiv e₂).module ↥S
    ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) ≃ₗ[↥S]
      (M.carrier × M.carrier) :=
  (e₁.baerFiberKernelAddEquiv e₂).linearEquiv ↥S

/-- Multiplication by a lift in the fiber preserves its kernel. -/
theorem FramedSquareZeroExtension.baerFiber_mul_kernel_mem
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (a : ↥(e₁.baerFiber e₂))
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    a * x.val ∈ RingHom.ker (e₁.baerFiberProj e₂).toRingHom := by
  rw [RingHom.mem_ker, map_mul]
  have hx : (e₁.baerFiberProj e₂).toRingHom x.val = 0 := x.property
  rw [hx, mul_zero]

/-- Under the two framings, multiplication by a lift is the ordinary
coefficient action on each coordinate. This pins the local scalar transport
to the square-zero extension action. -/
theorem FramedSquareZeroExtension.baerFiberKernel_mul_coordinates
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (a : ↥(e₁.baerFiber e₂))
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁.baerFiberKernelAddEquiv e₂
        ⟨a * x.val, FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a x⟩ =
      (e₁.baerFiberProj e₂ a) • (e₁.baerFiberKernelAddEquiv e₂ x) := by
  letI := e₁.kerMod
  letI := e₂.kerMod
  apply Prod.ext
  · let y : ↥e₁.ker :=
      ⟨x.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ x⟩
    have hmul := e₁.smul_eq_lift_mul
      (e₁.baerFiberProj e₂ a) y a.val.1 rfl
    have hy :
        (⟨a.val.1 * x.val.val.1,
            FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂
              ⟨a * x.val,
                FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a x⟩⟩ : ↥e₁.ker) =
          (e₁.baerFiberProj e₂ a) • y :=
      Subtype.ext hmul.symm
    change e₁.kerIso
        ⟨a.val.1 * x.val.val.1,
          FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂
            ⟨a * x.val, FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a x⟩⟩ =
      (e₁.baerFiberProj e₂ a) • e₁.kerIso y
    rw [hy]
    exact e₁.kerIso.map_smul (e₁.baerFiberProj e₂ a) y
  · let y : ↥e₂.ker :=
      ⟨x.val.val.2, FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ x⟩
    have hproj : e₂.proj.hom a.val.2 = e₁.baerFiberProj e₂ a :=
      a.property.symm
    have hmul := e₂.smul_eq_lift_mul
      (e₁.baerFiberProj e₂ a) y a.val.2 hproj
    have hy :
        (⟨a.val.2 * x.val.val.2,
            FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂
              ⟨a * x.val,
                FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a x⟩⟩ : ↥e₂.ker) =
          (e₁.baerFiberProj e₂ a) • y :=
      Subtype.ext hmul.symm
    change e₂.kerIso
        ⟨a.val.2 * x.val.val.2,
          FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂
            ⟨a * x.val, FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a x⟩⟩ =
      (e₁.baerFiberProj e₂ a) • e₂.kerIso y
    rw [hy]
    exact e₂.kerIso.map_smul (e₁.baerFiberProj e₂ a) y

/-- Add the two framed kernel coordinates. This is the kernel map through
which the anti-diagonal quotient will identify the coefficient module. -/
noncomputable def FramedSquareZeroExtension.baerFiberKernelSum
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    letI := (e₁.baerFiberKernelAddEquiv e₂).module ↥S
    ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) →ₗ[↥S] M.carrier := by
  letI := (e₁.baerFiberKernelAddEquiv e₂).module ↥S
  exact (LinearMap.fst ↥S M.carrier M.carrier +
    LinearMap.snd ↥S M.carrier M.carrier).comp
      (e₁.baerFiberKernelLinearEquiv e₂).toLinearMap

/-- The total kernel map is the sum of the two fixed framings. -/
theorem FramedSquareZeroExtension.baerFiberKernelSum_apply
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁.baerFiberKernelSum e₂ x =
      (e₁.baerFiberKernelAddEquiv e₂ x).1 +
        (e₁.baerFiberKernelAddEquiv e₂ x).2 :=
  rfl

/-- The total framed kernel coordinate is compatible with multiplication
by any lift from the binary fiber. -/
theorem FramedSquareZeroExtension.baerFiberKernelSum_mul
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (a : ↥(e₁.baerFiber e₂))
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁.baerFiberKernelSum e₂
        ⟨a * x.val, FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a x⟩ =
      (e₁.baerFiberProj e₂ a) • (e₁.baerFiberKernelSum e₂ x) := by
  calc
    _ = (e₁.baerFiberKernelAddEquiv e₂
          ⟨a * x.val, FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a x⟩).1 +
        (e₁.baerFiberKernelAddEquiv e₂
          ⟨a * x.val, FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a x⟩).2 :=
      e₁.baerFiberKernelSum_apply e₂ _
    _ = ((e₁.baerFiberProj e₂ a) •
          (e₁.baerFiberKernelAddEquiv e₂ x)).1 +
        ((e₁.baerFiberProj e₂ a) •
          (e₁.baerFiberKernelAddEquiv e₂ x)).2 :=
      congrArg (fun z : M.carrier × M.carrier => z.1 + z.2)
        (e₁.baerFiberKernel_mul_coordinates e₂ a x)
    _ = (e₁.baerFiberProj e₂ a) •
        ((e₁.baerFiberKernelAddEquiv e₂ x).1 +
          (e₁.baerFiberKernelAddEquiv e₂ x).2) :=
      (smul_add _ _ _).symm
    _ = (e₁.baerFiberProj e₂ a) • (e₁.baerFiberKernelSum e₂ x) :=
      congrArg (fun m : M.carrier => (e₁.baerFiberProj e₂ a) • m)
        (e₁.baerFiberKernelSum_apply e₂ x).symm

/-- The first framed kernel summand maps to its coefficient unchanged. -/
theorem FramedSquareZeroExtension.baerFiberKernelSum_fst
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (m : M.carrier) :
    e₁.baerFiberKernelSum e₂
      ((e₁.baerFiberKernelAddEquiv e₂).symm (m, 0)) = m := by
  calc
    _ = (e₁.baerFiberKernelAddEquiv e₂
          ((e₁.baerFiberKernelAddEquiv e₂).symm (m, 0))).1 +
        (e₁.baerFiberKernelAddEquiv e₂
          ((e₁.baerFiberKernelAddEquiv e₂).symm (m, 0))).2 :=
      e₁.baerFiberKernelSum_apply e₂ _
    _ = (m, (0 : M.carrier)).1 + (m, (0 : M.carrier)).2 :=
      congrArg (fun z : M.carrier × M.carrier => z.1 + z.2)
        ((e₁.baerFiberKernelAddEquiv e₂).apply_symm_apply (m, 0))
    _ = m := add_zero m

/-- The second framed kernel summand maps to its coefficient unchanged. -/
theorem FramedSquareZeroExtension.baerFiberKernelSum_snd
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (m : M.carrier) :
    e₁.baerFiberKernelSum e₂
      ((e₁.baerFiberKernelAddEquiv e₂).symm (0, m)) = m := by
  calc
    _ = (e₁.baerFiberKernelAddEquiv e₂
          ((e₁.baerFiberKernelAddEquiv e₂).symm (0, m))).1 +
        (e₁.baerFiberKernelAddEquiv e₂
          ((e₁.baerFiberKernelAddEquiv e₂).symm (0, m))).2 :=
      e₁.baerFiberKernelSum_apply e₂ _
    _ = ((0 : M.carrier), m).1 + ((0 : M.carrier), m).2 :=
      congrArg (fun z : M.carrier × M.carrier => z.1 + z.2)
        ((e₁.baerFiberKernelAddEquiv e₂).apply_symm_apply (0, m))
    _ = m := zero_add m

/-- Either kernel summand makes the total kernel map surjective. -/
theorem FramedSquareZeroExtension.baerFiberKernelSum_surjective
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    Function.Surjective (e₁.baerFiberKernelSum e₂) :=
  fun m => ⟨(e₁.baerFiberKernelAddEquiv e₂).symm (m, 0),
    e₁.baerFiberKernelSum_fst e₂ m⟩


end CommAlgCat
