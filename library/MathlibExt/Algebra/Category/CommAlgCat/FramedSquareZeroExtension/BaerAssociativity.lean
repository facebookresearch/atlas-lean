/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerLaws

/-!
# Baer associativity from one simultaneous triple fiber

Three framed square-zero extensions have a simultaneous fiber over the base algebra. The
sum of its three kernel coordinates defines one ideal. Its two maps to the parenthesized
binary sums are surjective, preserve the projection and framing, and have this same kernel.
The native first-isomorphism comparisons therefore prove a framed equivalence and associativity
on extension classes. No associativity equation is supplied as an input.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-! ### Associativity from one simultaneous triple fiber -/

noncomputable def FramedSquareZeroExtension.baerTripleCoord₁
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ((↥e₁.E × ↥e₂.E) × ↥e₃.E) →ₐ[k] ↥e₁.E :=
  (AlgHom.fst k ↥e₁.E ↥e₂.E).comp
    (AlgHom.fst k (↥e₁.E × ↥e₂.E) ↥e₃.E)

noncomputable def FramedSquareZeroExtension.baerTripleCoord₂
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ((↥e₁.E × ↥e₂.E) × ↥e₃.E) →ₐ[k] ↥e₂.E :=
  (AlgHom.snd k ↥e₁.E ↥e₂.E).comp
    (AlgHom.fst k (↥e₁.E × ↥e₂.E) ↥e₃.E)

noncomputable def FramedSquareZeroExtension.baerTripleCoord₃
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ((↥e₁.E × ↥e₂.E) × ↥e₃.E) →ₐ[k] ↥e₃.E :=
  AlgHom.snd k (↥e₁.E × ↥e₂.E) ↥e₃.E

noncomputable def FramedSquareZeroExtension.baerTripleAmbientProj₁
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ((↥e₁.E × ↥e₂.E) × ↥e₃.E) →ₐ[k] ↥S :=
  e₁.proj.hom.comp (FramedSquareZeroExtension.baerTripleCoord₁ e₁ e₂ e₃)

noncomputable def FramedSquareZeroExtension.baerTripleAmbientProj₂
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ((↥e₁.E × ↥e₂.E) × ↥e₃.E) →ₐ[k] ↥S :=
  e₂.proj.hom.comp (FramedSquareZeroExtension.baerTripleCoord₂ e₁ e₂ e₃)

noncomputable def FramedSquareZeroExtension.baerTripleAmbientProj₃
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ((↥e₁.E × ↥e₂.E) × ↥e₃.E) →ₐ[k] ↥S :=
  e₃.proj.hom.comp (FramedSquareZeroExtension.baerTripleCoord₃ e₁ e₂ e₃)

/-- The literal simultaneous fiber of three framed extensions. It is the
intersection of the equalizers `p₁ = p₂` and `p₁ = p₃`. -/
noncomputable def FramedSquareZeroExtension.baerTripleFiber
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    Subalgebra k ((↥e₁.E × ↥e₂.E) × ↥e₃.E) :=
  AlgHom.equalizer (FramedSquareZeroExtension.baerTripleAmbientProj₁ e₁ e₂ e₃)
      (FramedSquareZeroExtension.baerTripleAmbientProj₂ e₁ e₂ e₃) ⊓
    AlgHom.equalizer (FramedSquareZeroExtension.baerTripleAmbientProj₁ e₁ e₂ e₃)
      (FramedSquareZeroExtension.baerTripleAmbientProj₃ e₁ e₂ e₃)

/-- Membership in the simultaneous fiber is equality of all three
projections. -/
@[simp]
theorem FramedSquareZeroExtension.mem_baerTripleFiber
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (x : (↥e₁.E × ↥e₂.E) × ↥e₃.E) :
    x ∈ e₁.baerTripleFiber e₂ e₃ ↔
      e₁.proj.hom x.1.1 = e₂.proj.hom x.1.2 ∧
        e₁.proj.hom x.1.1 = e₃.proj.hom x.2 :=
  Iff.rfl

/-- The common projection from the simultaneous triple fiber. -/
noncomputable def FramedSquareZeroExtension.baerTripleProj
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k] ↥S :=
  (FramedSquareZeroExtension.baerTripleAmbientProj₁ e₁ e₂ e₃).comp
    (e₁.baerTripleFiber e₂ e₃).val

@[simp]
theorem FramedSquareZeroExtension.baerTripleProj_apply
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (x : ↥(e₁.baerTripleFiber e₂ e₃)) :
    e₁.baerTripleProj e₂ e₃ x = e₁.proj.hom x.val.1.1 :=
  rfl

theorem FramedSquareZeroExtension.baerTripleProj_surjective
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    Function.Surjective (e₁.baerTripleProj e₂ e₃) := by
  intro s
  obtain ⟨x₁, hx₁⟩ := e₁.proj_surj s
  obtain ⟨x₂, hx₂⟩ := e₂.proj_surj s
  obtain ⟨x₃, hx₃⟩ := e₃.proj_surj s
  refine ⟨⟨((x₁, x₂), x₃), ?_⟩, hx₁⟩
  exact ⟨hx₁.trans hx₂.symm, hx₁.trans hx₃.symm⟩

theorem FramedSquareZeroExtension.baerTripleKernel_fst_mem
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    z.val.val.1.1 ∈ e₁.ker := by
  rw [e₁.ker_eq, RingHom.mem_ker]
  exact z.property

theorem FramedSquareZeroExtension.baerTripleKernel_snd_mem
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    z.val.val.1.2 ∈ e₂.ker := by
  rw [e₂.ker_eq, RingHom.mem_ker]
  exact z.val.property.1.symm.trans z.property

theorem FramedSquareZeroExtension.baerTripleKernel_third_mem
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    z.val.val.2 ∈ e₃.ker := by
  rw [e₃.ker_eq, RingHom.mem_ker]
  exact z.val.property.2.symm.trans z.property

/-- Triple kernel coordinates in the three fixed coefficient framings. -/
noncomputable def FramedSquareZeroExtension.baerTripleKernelAddEquiv
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom) ≃+
      ((M.carrier × M.carrier) × M.carrier) where
  toFun z :=
    ((e₁.kerIso ⟨z.val.val.1.1, FramedSquareZeroExtension.baerTripleKernel_fst_mem e₁ e₂ e₃ z⟩,
      e₂.kerIso ⟨z.val.val.1.2, FramedSquareZeroExtension.baerTripleKernel_snd_mem e₁ e₂ e₃ z⟩),
      e₃.kerIso ⟨z.val.val.2, FramedSquareZeroExtension.baerTripleKernel_third_mem e₁ e₂ e₃ z⟩)
  invFun m := by
    let x₁ := e₁.kerIso.symm m.1.1
    let x₂ := e₂.kerIso.symm m.1.2
    let x₃ := e₃.kerIso.symm m.2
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
    have hx₃ : e₃.proj.hom x₃.val = 0 := by
      have h : x₃.val ∈ RingHom.ker e₃.proj.hom.toRingHom := by
        rw [← e₃.ker_eq]
        exact x₃.property
      exact RingHom.mem_ker.mp h
    exact ⟨⟨((x₁.val, x₂.val), x₃.val),
      ⟨hx₁.trans hx₂.symm, hx₁.trans hx₃.symm⟩⟩, hx₁⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · exact congrArg Subtype.val (e₁.kerIso.symm_apply_apply _)
      · exact congrArg Subtype.val (e₂.kerIso.symm_apply_apply _)
    · exact congrArg Subtype.val (e₃.kerIso.symm_apply_apply _)
  right_inv m := by
    apply Prod.ext
    · apply Prod.ext
      · exact e₁.kerIso.apply_symm_apply m.1.1
      · exact e₂.kerIso.apply_symm_apply m.1.2
    · exact e₃.kerIso.apply_symm_apply m.2
  map_add' x y := by
    apply Prod.ext
    · apply Prod.ext
      · exact e₁.kerIso.map_add
          ⟨x.val.val.1.1, FramedSquareZeroExtension.baerTripleKernel_fst_mem e₁ e₂ e₃ x⟩
          ⟨y.val.val.1.1, FramedSquareZeroExtension.baerTripleKernel_fst_mem e₁ e₂ e₃ y⟩
      · exact e₂.kerIso.map_add
          ⟨x.val.val.1.2, FramedSquareZeroExtension.baerTripleKernel_snd_mem e₁ e₂ e₃ x⟩
          ⟨y.val.val.1.2, FramedSquareZeroExtension.baerTripleKernel_snd_mem e₁ e₂ e₃ y⟩
    · exact e₃.kerIso.map_add
        ⟨x.val.val.2, FramedSquareZeroExtension.baerTripleKernel_third_mem e₁ e₂ e₃ x⟩
        ⟨y.val.val.2, FramedSquareZeroExtension.baerTripleKernel_third_mem e₁ e₂ e₃ y⟩

noncomputable def FramedSquareZeroExtension.baerTripleKernelLinearEquiv
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    letI := (e₁.baerTripleKernelAddEquiv e₂ e₃).module ↥S
    ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom) ≃ₗ[↥S]
      ((M.carrier × M.carrier) × M.carrier) :=
  (e₁.baerTripleKernelAddEquiv e₂ e₃).linearEquiv ↥S

/-- The left-associated total of the three framed kernel coordinates. -/
noncomputable def FramedSquareZeroExtension.baerTripleKernelSum
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    letI := (e₁.baerTripleKernelAddEquiv e₂ e₃).module ↥S
    ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom) →ₗ[↥S] M.carrier := by
  letI := (e₁.baerTripleKernelAddEquiv e₂ e₃).module ↥S
  let fstPair := LinearMap.fst ↥S (M.carrier × M.carrier) M.carrier
  let first := (LinearMap.fst ↥S M.carrier M.carrier).comp fstPair
  let second := (LinearMap.snd ↥S M.carrier M.carrier).comp fstPair
  let third := LinearMap.snd ↥S (M.carrier × M.carrier) M.carrier
  exact ((first + second) + third).comp
    (e₁.baerTripleKernelLinearEquiv e₂ e₃).toLinearMap

theorem FramedSquareZeroExtension.baerTripleKernelSum_apply
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    e₁.baerTripleKernelSum e₂ e₃ z =
      (e₁.baerTripleKernelAddEquiv e₂ e₃ z).1.1 +
        (e₁.baerTripleKernelAddEquiv e₂ e₃ z).1.2 +
          (e₁.baerTripleKernelAddEquiv e₂ e₃ z).2 :=
  rfl

theorem FramedSquareZeroExtension.baerTriple_mul_kernel_mem
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (a : ↥(e₁.baerTripleFiber e₂ e₃))
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    a * z.val ∈ RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom := by
  rw [RingHom.mem_ker, map_mul, z.property, mul_zero]

theorem FramedSquareZeroExtension.baerTripleKernel_mul_coordinates
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (a : ↥(e₁.baerTripleFiber e₂ e₃))
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    e₁.baerTripleKernelAddEquiv e₂ e₃
        ⟨a * z.val, FramedSquareZeroExtension.baerTriple_mul_kernel_mem e₁ e₂ e₃ a z⟩ =
      (e₁.baerTripleProj e₂ e₃ a) •
        (e₁.baerTripleKernelAddEquiv e₂ e₃ z) := by
  letI := e₁.kerMod
  letI := e₂.kerMod
  letI := e₃.kerMod
  apply Prod.ext
  · apply Prod.ext
    · let x : ↥e₁.ker :=
        ⟨z.val.val.1.1, FramedSquareZeroExtension.baerTripleKernel_fst_mem e₁ e₂ e₃ z⟩
      have hmul := e₁.smul_eq_lift_mul
        (e₁.baerTripleProj e₂ e₃ a) x a.val.1.1 rfl
      have hx :
          (⟨(a * z.val).val.1.1,
            FramedSquareZeroExtension.baerTripleKernel_fst_mem e₁ e₂ e₃
              ⟨a * z.val,
                FramedSquareZeroExtension.baerTriple_mul_kernel_mem e₁ e₂ e₃ a z⟩⟩ : ↥e₁.ker) =
            (e₁.baerTripleProj e₂ e₃ a) • x := by
        apply Subtype.ext
        exact hmul.symm
      change e₁.kerIso _ = (e₁.baerTripleProj e₂ e₃ a) • e₁.kerIso x
      rw [hx]
      exact e₁.kerIso.map_smul _ _
    · let x : ↥e₂.ker :=
        ⟨z.val.val.1.2, FramedSquareZeroExtension.baerTripleKernel_snd_mem e₁ e₂ e₃ z⟩
      have hp : e₂.proj.hom a.val.1.2 = e₁.baerTripleProj e₂ e₃ a :=
        a.property.1.symm
      have hmul := e₂.smul_eq_lift_mul
        (e₁.baerTripleProj e₂ e₃ a) x a.val.1.2 hp
      have hx :
          (⟨(a * z.val).val.1.2,
            FramedSquareZeroExtension.baerTripleKernel_snd_mem e₁ e₂ e₃
              ⟨a * z.val,
                FramedSquareZeroExtension.baerTriple_mul_kernel_mem e₁ e₂ e₃ a z⟩⟩ : ↥e₂.ker) =
            (e₁.baerTripleProj e₂ e₃ a) • x := by
        apply Subtype.ext
        exact hmul.symm
      change e₂.kerIso _ = (e₁.baerTripleProj e₂ e₃ a) • e₂.kerIso x
      rw [hx]
      exact e₂.kerIso.map_smul _ _
  · let x : ↥e₃.ker :=
      ⟨z.val.val.2, FramedSquareZeroExtension.baerTripleKernel_third_mem e₁ e₂ e₃ z⟩
    have hp : e₃.proj.hom a.val.2 = e₁.baerTripleProj e₂ e₃ a :=
      a.property.2.symm
    have hmul := e₃.smul_eq_lift_mul
      (e₁.baerTripleProj e₂ e₃ a) x a.val.2 hp
    have hx :
        (⟨(a * z.val).val.2,
          FramedSquareZeroExtension.baerTripleKernel_third_mem e₁ e₂ e₃
            ⟨a * z.val,
              FramedSquareZeroExtension.baerTriple_mul_kernel_mem e₁ e₂ e₃ a z⟩⟩ : ↥e₃.ker) =
          (e₁.baerTripleProj e₂ e₃ a) • x := by
      apply Subtype.ext
      exact hmul.symm
    change e₃.kerIso _ = (e₁.baerTripleProj e₂ e₃ a) • e₃.kerIso x
    rw [hx]
    exact e₃.kerIso.map_smul _ _

theorem FramedSquareZeroExtension.baerTripleKernelSum_mul
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (a : ↥(e₁.baerTripleFiber e₂ e₃))
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    e₁.baerTripleKernelSum e₂ e₃
        ⟨a * z.val, FramedSquareZeroExtension.baerTriple_mul_kernel_mem e₁ e₂ e₃ a z⟩ =
      (e₁.baerTripleProj e₂ e₃ a) • e₁.baerTripleKernelSum e₂ e₃ z := by
  rw [e₁.baerTripleKernelSum_apply, e₁.baerTripleKernelSum_apply,
    e₁.baerTripleKernel_mul_coordinates]
  change
    (e₁.baerTripleProj e₂ e₃ a) •
          (e₁.baerTripleKernelAddEquiv e₂ e₃ z).1.1 +
        (e₁.baerTripleProj e₂ e₃ a) •
          (e₁.baerTripleKernelAddEquiv e₂ e₃ z).1.2 +
      (e₁.baerTripleProj e₂ e₃ a) •
        (e₁.baerTripleKernelAddEquiv e₂ e₃ z).2 =
      (e₁.baerTripleProj e₂ e₃ a) •
        ((e₁.baerTripleKernelAddEquiv e₂ e₃ z).1.1 +
          (e₁.baerTripleKernelAddEquiv e₂ e₃ z).1.2 +
            (e₁.baerTripleKernelAddEquiv e₂ e₃ z).2)
  rw [smul_add, smul_add]

/-- The simultaneous total-zero ideal in the triple fiber. -/
noncomputable def FramedSquareZeroExtension.baerTripleIdeal
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) : Ideal ↥(e₁.baerTripleFiber e₂ e₃) := by
  letI := (e₁.baerTripleKernelAddEquiv e₂ e₃).module ↥S
  exact
    { carrier := {x | ∃ hx : e₁.baerTripleProj e₂ e₃ x = 0,
        e₁.baerTripleKernelSum e₂ e₃ ⟨x, hx⟩ = 0}
      zero_mem' := by
        refine ⟨map_zero _, ?_⟩
        change e₁.baerTripleKernelSum e₂ e₃ 0 = 0
        exact map_zero _
      add_mem' := by
        intro x y hx hy
        obtain ⟨hx, hsumx⟩ := hx
        obtain ⟨hy, hsumy⟩ := hy
        refine ⟨by rw [map_add, hx, hy, add_zero], ?_⟩
        change e₁.baerTripleKernelSum e₂ e₃
          (⟨x, hx⟩ + ⟨y, hy⟩) = 0
        rw [map_add, hsumx, hsumy, add_zero]
      smul_mem' := by
        intro a x hx
        obtain ⟨hx, hsum⟩ := hx
        refine ⟨by rw [smul_eq_mul, map_mul, hx, mul_zero], ?_⟩
        change e₁.baerTripleKernelSum e₂ e₃
          ⟨a * x, FramedSquareZeroExtension.baerTriple_mul_kernel_mem e₁ e₂ e₃ a ⟨x, hx⟩⟩ = 0
        rw [e₁.baerTripleKernelSum_mul e₂ e₃ a ⟨x, hx⟩, hsum, smul_zero] }

@[simp]
theorem FramedSquareZeroExtension.mem_baerTripleIdeal
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (x : ↥(e₁.baerTripleFiber e₂ e₃)) :
    x ∈ e₁.baerTripleIdeal e₂ e₃ ↔
      ∃ hx : e₁.baerTripleProj e₂ e₃ x = 0,
        e₁.baerTripleKernelSum e₂ e₃ ⟨x, hx⟩ = 0 :=
  Iff.rfl

noncomputable def FramedSquareZeroExtension.baerTripleToFiber12
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k] ↥(e₁.baerFiber e₂) :=
  (((AlgHom.fst k (↥e₁.E × ↥e₂.E) ↥e₃.E).comp
      (e₁.baerTripleFiber e₂ e₃).val).codRestrict
    (e₁.baerFiber e₂) (fun x => x.property.1))

noncomputable def FramedSquareZeroExtension.baerTripleToFiber23
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k] ↥(e₂.baerFiber e₃) :=
  (((FramedSquareZeroExtension.baerTripleCoord₂ e₁ e₂ e₃).prod
      (FramedSquareZeroExtension.baerTripleCoord₃ e₁ e₂ e₃)).comp
      (e₁.baerTripleFiber e₂ e₃).val).codRestrict
    (e₂.baerFiber e₃) (fun x => x.property.1.symm.trans x.property.2)

/-- The simultaneous triple fiber maps to the raw outer left fiber by first
quotienting its first two coordinates. -/
noncomputable def FramedSquareZeroExtension.baerTripleLeftRaw
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k]
      ↥((e₁.baerSumRep e₂).baerFiber e₃) := by
  let q12 : ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k] ↥(e₁.baerSumRep e₂).E :=
    (Ideal.Quotient.mkₐ k (e₁.baerIdeal e₂)).comp
      (FramedSquareZeroExtension.baerTripleToFiber12 e₁ e₂ e₃)
  let c3 : ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k] ↥e₃.E :=
    (FramedSquareZeroExtension.baerTripleCoord₃ e₁ e₂ e₃).comp (e₁.baerTripleFiber e₂ e₃).val
  exact (q12.prod c3).codRestrict ((e₁.baerSumRep e₂).baerFiber e₃)
    (fun x => by
      change (e₁.baerQuotientProj e₂).hom
          (Ideal.Quotient.mk (e₁.baerIdeal e₂)
            (FramedSquareZeroExtension.baerTripleToFiber12 e₁ e₂ e₃ x)) = e₃.proj.hom x.val.2
      rw [e₁.baerQuotientProj_mk]
      exact x.property.2)

/-- The simultaneous triple fiber maps to the raw outer right fiber by first
quotienting its last two coordinates. -/
noncomputable def FramedSquareZeroExtension.baerTripleRightRaw
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k]
      ↥(e₁.baerFiber (e₂.baerSumRep e₃)) := by
  let c1 : ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k] ↥e₁.E :=
    (FramedSquareZeroExtension.baerTripleCoord₁ e₁ e₂ e₃).comp (e₁.baerTripleFiber e₂ e₃).val
  let q23 : ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k] ↥(e₂.baerSumRep e₃).E :=
    (Ideal.Quotient.mkₐ k (e₂.baerIdeal e₃)).comp
      (FramedSquareZeroExtension.baerTripleToFiber23 e₁ e₂ e₃)
  exact (c1.prod q23).codRestrict (e₁.baerFiber (e₂.baerSumRep e₃))
    (fun x => by
      change e₁.proj.hom x.val.1.1 =
        (e₂.baerQuotientProj e₃).hom
          (Ideal.Quotient.mk (e₂.baerIdeal e₃)
            (FramedSquareZeroExtension.baerTripleToFiber23 e₁ e₂ e₃ x))
      rw [e₂.baerQuotientProj_mk]
      exact x.property.1)

/-- The explicit map from the simultaneous fiber to the left-associated Baer
representative. -/
noncomputable def FramedSquareZeroExtension.baerTripleLeftMap
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k]
      ↥((e₁.baerSumRep e₂).baerSumRep e₃).E :=
  (Ideal.Quotient.mkₐ k ((e₁.baerSumRep e₂).baerIdeal e₃)).comp
    (FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃)

/-- The explicit map from the simultaneous fiber to the right-associated
Baer representative. -/
noncomputable def FramedSquareZeroExtension.baerTripleRightMap
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerTripleFiber e₂ e₃) →ₐ[k]
      ↥(e₁.baerSumRep (e₂.baerSumRep e₃)).E :=
  (Ideal.Quotient.mkₐ k (e₁.baerIdeal (e₂.baerSumRep e₃))).comp
    (FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃)

theorem FramedSquareZeroExtension.baerTripleLeftMap_surjective
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    Function.Surjective (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃) := by
  intro q
  obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective k
    ((e₁.baerSumRep e₂).baerIdeal e₃) q
  obtain ⟨x12, hx12⟩ := Ideal.Quotient.mkₐ_surjective k
    (e₁.baerIdeal e₂) y.val.1
  have h13 : e₁.proj.hom x12.val.1 = e₃.proj.hom y.val.2 := by
    calc
      _ = (e₁.baerQuotientProj e₂).hom
          (Ideal.Quotient.mk (e₁.baerIdeal e₂) x12) :=
        (e₁.baerQuotientProj_mk e₂ x12).symm
      _ = (e₁.baerQuotientProj e₂).hom y.val.1 :=
        congrArg (e₁.baerQuotientProj e₂).hom hx12
      _ = e₃.proj.hom y.val.2 := y.property
  let t : ↥(e₁.baerTripleFiber e₂ e₃) :=
    ⟨((x12.val.1, x12.val.2), y.val.2), ⟨x12.property, h13⟩⟩
  have hraw : FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃ t = y := by
    apply Subtype.ext
    apply Prod.ext
    · exact hx12
    · rfl
  refine ⟨t, ?_⟩
  change (Ideal.Quotient.mkₐ k ((e₁.baerSumRep e₂).baerIdeal e₃))
      (FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃ t) = q
  exact (congrArg (Ideal.Quotient.mkₐ k ((e₁.baerSumRep e₂).baerIdeal e₃))
    hraw).trans hy

theorem FramedSquareZeroExtension.baerTripleRightMap_surjective
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    Function.Surjective (FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃) := by
  intro q
  obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective k
    (e₁.baerIdeal (e₂.baerSumRep e₃)) q
  obtain ⟨x23, hx23⟩ := Ideal.Quotient.mkₐ_surjective k
    (e₂.baerIdeal e₃) y.val.2
  have h12 : e₁.proj.hom y.val.1 = e₂.proj.hom x23.val.1 := by
    calc
      _ = (e₂.baerQuotientProj e₃).hom y.val.2 := y.property
      _ = (e₂.baerQuotientProj e₃).hom
          (Ideal.Quotient.mk (e₂.baerIdeal e₃) x23) :=
        congrArg (e₂.baerQuotientProj e₃).hom hx23.symm
      _ = e₂.proj.hom x23.val.1 := e₂.baerQuotientProj_mk e₃ x23
  have h13 : e₁.proj.hom y.val.1 = e₃.proj.hom x23.val.2 :=
    h12.trans x23.property
  let t : ↥(e₁.baerTripleFiber e₂ e₃) :=
    ⟨((y.val.1, x23.val.1), x23.val.2), ⟨h12, h13⟩⟩
  have hraw : FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃ t = y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact hx23
  refine ⟨t, ?_⟩
  change (Ideal.Quotient.mkₐ k (e₁.baerIdeal (e₂.baerSumRep e₃)))
      (FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃ t) = q
  exact (congrArg (Ideal.Quotient.mkₐ k (e₁.baerIdeal (e₂.baerSumRep e₃)))
    hraw).trans hy

theorem FramedSquareZeroExtension.baerTripleLeftMap_proj
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (t : ↥(e₁.baerTripleFiber e₂ e₃)) :
    ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom
        (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t) = e₁.baerTripleProj e₂ e₃ t := by
  change ((e₁.baerSumRep e₂).baerQuotientProj e₃).hom
      (Ideal.Quotient.mk ((e₁.baerSumRep e₂).baerIdeal e₃)
        (FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃ t)) = _
  rw [(e₁.baerSumRep e₂).baerQuotientProj_mk]
  change (e₁.baerQuotientProj e₂).hom
      (Ideal.Quotient.mk (e₁.baerIdeal e₂)
        (FramedSquareZeroExtension.baerTripleToFiber12 e₁ e₂ e₃ t)) = _
  rw [e₁.baerQuotientProj_mk]
  rfl

theorem FramedSquareZeroExtension.baerTripleRightMap_proj
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (t : ↥(e₁.baerTripleFiber e₂ e₃)) :
    (e₁.baerSumRep (e₂.baerSumRep e₃)).proj.hom
        (FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ t) = e₁.baerTripleProj e₂ e₃ t := by
  change (e₁.baerQuotientProj (e₂.baerSumRep e₃)).hom
      (Ideal.Quotient.mk (e₁.baerIdeal (e₂.baerSumRep e₃))
        (FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃ t)) = _
  rw [e₁.baerQuotientProj_mk]
  rfl

theorem FramedSquareZeroExtension.baerTripleLeftRaw_proj
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (t : ↥(e₁.baerTripleFiber e₂ e₃)) :
    (e₁.baerSumRep e₂).baerFiberProj e₃
        (FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃ t) = e₁.baerTripleProj e₂ e₃ t := by
  change (e₁.baerQuotientProj e₂).hom
      (Ideal.Quotient.mk (e₁.baerIdeal e₂)
        (FramedSquareZeroExtension.baerTripleToFiber12 e₁ e₂ e₃ t)) = _
  rw [e₁.baerQuotientProj_mk]
  rfl

theorem FramedSquareZeroExtension.baerTripleRightRaw_proj
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (t : ↥(e₁.baerTripleFiber e₂ e₃)) :
    e₁.baerFiberProj (e₂.baerSumRep e₃)
        (FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃ t) = e₁.baerTripleProj e₂ e₃ t :=
  rfl

noncomputable def FramedSquareZeroExtension.baerTripleKernel12
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) :=
  ⟨FramedSquareZeroExtension.baerTripleToFiber12 e₁ e₂ e₃ z.val, z.property⟩

noncomputable def FramedSquareZeroExtension.baerTripleKernel23
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    ↥(RingHom.ker (e₂.baerFiberProj e₃).toRingHom) :=
  ⟨FramedSquareZeroExtension.baerTripleToFiber23 e₁ e₂ e₃ z.val,
    z.val.property.1.symm.trans z.property⟩

noncomputable def FramedSquareZeroExtension.baerTripleLeftOuterKernel
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    ↥(RingHom.ker
      ((e₁.baerSumRep e₂).baerFiberProj e₃).toRingHom) :=
  ⟨FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃ z.val,
    (FramedSquareZeroExtension.baerTripleLeftRaw_proj e₁ e₂ e₃ z.val).trans z.property⟩

noncomputable def FramedSquareZeroExtension.baerTripleRightOuterKernel
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    ↥(RingHom.ker
      (e₁.baerFiberProj (e₂.baerSumRep e₃)).toRingHom) :=
  ⟨FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃ z.val,
    (FramedSquareZeroExtension.baerTripleRightRaw_proj e₁ e₂ e₃ z.val).trans z.property⟩

theorem FramedSquareZeroExtension.baerTripleLeftRaw_sum
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    (e₁.baerSumRep e₂).baerFiberKernelSum e₃
        (FramedSquareZeroExtension.baerTripleLeftOuterKernel e₁ e₂ e₃ z) =
      e₁.baerTripleKernelSum e₂ e₃ z := by
  rw [(e₁.baerSumRep e₂).baerFiberKernelSum_apply,
    e₁.baerTripleKernelSum_apply]
  change
    (e₁.baerSumRep e₂).kerIso
          (e₁.baerKernelMap e₂ (FramedSquareZeroExtension.baerTripleKernel12 e₁ e₂ e₃ z)) +
        e₃.kerIso
          ⟨z.val.val.2, FramedSquareZeroExtension.baerTripleKernel_third_mem e₁ e₂ e₃ z⟩ = _
  rw [e₁.baerSumRep_kerIso_map]
  rfl

theorem FramedSquareZeroExtension.baerTripleRightRaw_sum
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom)) :
    e₁.baerFiberKernelSum (e₂.baerSumRep e₃)
        (FramedSquareZeroExtension.baerTripleRightOuterKernel e₁ e₂ e₃ z) =
      e₁.baerTripleKernelSum e₂ e₃ z := by
  rw [e₁.baerFiberKernelSum_apply, e₁.baerTripleKernelSum_apply]
  change
    e₁.kerIso ⟨z.val.val.1.1, FramedSquareZeroExtension.baerTripleKernel_fst_mem e₁ e₂ e₃ z⟩ +
        (e₂.baerSumRep e₃).kerIso
          (e₂.baerKernelMap e₃ (FramedSquareZeroExtension.baerTripleKernel23 e₁ e₂ e₃ z)) = _
  rw [e₂.baerSumRep_kerIso_map]
  exact (add_assoc _ _ _).symm

theorem FramedSquareZeroExtension.baerTripleLeftMap_frame
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom))
    (h : FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ z.val ∈
      ((e₁.baerSumRep e₂).baerSumRep e₃).ker) :
    ((e₁.baerSumRep e₂).baerSumRep e₃).kerIso
        ⟨FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ z.val, h⟩ =
      e₁.baerTripleKernelSum e₂ e₃ z := by
  have hsub :
      (⟨FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ z.val, h⟩ :
        ↥((e₁.baerSumRep e₂).baerSumRep e₃).ker) =
      (e₁.baerSumRep e₂).baerKernelMap e₃
        (FramedSquareZeroExtension.baerTripleLeftOuterKernel e₁ e₂ e₃ z) := by
    apply Subtype.ext
    rfl
  rw [hsub, (e₁.baerSumRep e₂).baerSumRep_kerIso_map]
  exact FramedSquareZeroExtension.baerTripleLeftRaw_sum e₁ e₂ e₃ z

theorem FramedSquareZeroExtension.baerTripleRightMap_frame
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M)
    (z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom))
    (h : FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ z.val ∈
      (e₁.baerSumRep (e₂.baerSumRep e₃)).ker) :
    (e₁.baerSumRep (e₂.baerSumRep e₃)).kerIso
        ⟨FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ z.val, h⟩ =
      e₁.baerTripleKernelSum e₂ e₃ z := by
  have hsub :
      (⟨FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ z.val, h⟩ :
        ↥(e₁.baerSumRep (e₂.baerSumRep e₃)).ker) =
      e₁.baerKernelMap (e₂.baerSumRep e₃)
        (FramedSquareZeroExtension.baerTripleRightOuterKernel e₁ e₂ e₃ z) := by
    apply Subtype.ext
    rfl
  rw [hsub, e₁.baerSumRep_kerIso_map]
  exact FramedSquareZeroExtension.baerTripleRightRaw_sum e₁ e₂ e₃ z

theorem FramedSquareZeroExtension.baerTripleLeftMap_ker
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    RingHom.ker (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃).toRingHom =
      e₁.baerTripleIdeal e₂ e₃ := by
  ext t
  rw [RingHom.mem_ker]
  change Ideal.Quotient.mk ((e₁.baerSumRep e₂).baerIdeal e₃)
      (FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃ t) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro ht
    obtain ⟨ht0, hsum0⟩ :=
      ((e₁.baerSumRep e₂).mem_baerIdeal e₃
        (FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃ t)).mp ht
    have ht0' : e₁.baerTripleProj e₂ e₃ t = 0 :=
      (FramedSquareZeroExtension.baerTripleLeftRaw_proj e₁ e₂ e₃ t).symm.trans ht0
    let z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom) := ⟨t, ht0'⟩
    refine (e₁.mem_baerTripleIdeal e₂ e₃ t).mpr ⟨ht0', ?_⟩
    change (e₁.baerSumRep e₂).baerFiberKernelSum e₃
      (FramedSquareZeroExtension.baerTripleLeftOuterKernel e₁ e₂ e₃ z) = 0 at hsum0
    exact (FramedSquareZeroExtension.baerTripleLeftRaw_sum e₁ e₂ e₃ z).symm.trans hsum0
  · intro ht
    obtain ⟨ht0, hsum0⟩ := (e₁.mem_baerTripleIdeal e₂ e₃ t).mp ht
    let z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom) := ⟨t, ht0⟩
    refine ((e₁.baerSumRep e₂).mem_baerIdeal e₃
      (FramedSquareZeroExtension.baerTripleLeftRaw e₁ e₂ e₃ t)).mpr
      ⟨(FramedSquareZeroExtension.baerTripleLeftRaw_proj e₁ e₂ e₃ t).trans ht0, ?_⟩
    change (e₁.baerSumRep e₂).baerFiberKernelSum e₃
      (FramedSquareZeroExtension.baerTripleLeftOuterKernel e₁ e₂ e₃ z) = 0
    exact (FramedSquareZeroExtension.baerTripleLeftRaw_sum e₁ e₂ e₃ z).trans hsum0

theorem FramedSquareZeroExtension.baerTripleRightMap_ker
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    RingHom.ker (FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃).toRingHom =
      e₁.baerTripleIdeal e₂ e₃ := by
  ext t
  rw [RingHom.mem_ker]
  change Ideal.Quotient.mk (e₁.baerIdeal (e₂.baerSumRep e₃))
      (FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃ t) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro ht
    obtain ⟨ht0, hsum0⟩ :=
      (e₁.mem_baerIdeal (e₂.baerSumRep e₃)
        (FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃ t)).mp ht
    have ht0' : e₁.baerTripleProj e₂ e₃ t = 0 :=
      (FramedSquareZeroExtension.baerTripleRightRaw_proj e₁ e₂ e₃ t).symm.trans ht0
    let z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom) := ⟨t, ht0'⟩
    refine (e₁.mem_baerTripleIdeal e₂ e₃ t).mpr ⟨ht0', ?_⟩
    change e₁.baerFiberKernelSum (e₂.baerSumRep e₃)
      (FramedSquareZeroExtension.baerTripleRightOuterKernel e₁ e₂ e₃ z) = 0 at hsum0
    exact (FramedSquareZeroExtension.baerTripleRightRaw_sum e₁ e₂ e₃ z).symm.trans hsum0
  · intro ht
    obtain ⟨ht0, hsum0⟩ := (e₁.mem_baerTripleIdeal e₂ e₃ t).mp ht
    let z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom) := ⟨t, ht0⟩
    refine (e₁.mem_baerIdeal (e₂.baerSumRep e₃)
      (FramedSquareZeroExtension.baerTripleRightRaw e₁ e₂ e₃ t)).mpr
      ⟨(FramedSquareZeroExtension.baerTripleRightRaw_proj e₁ e₂ e₃ t).trans ht0, ?_⟩
    change e₁.baerFiberKernelSum (e₂.baerSumRep e₃)
      (FramedSquareZeroExtension.baerTripleRightOuterKernel e₁ e₂ e₃ z) = 0
    exact (FramedSquareZeroExtension.baerTripleRightRaw_sum e₁ e₂ e₃ z).trans hsum0

/-- The two parenthesizations of the binary Baer representative are framed
equivalent. Both are obtained from the same simultaneous triple fiber by
quotienting its total-zero kernel. -/
theorem FramedSquareZeroExtension.Equiv.baerSumRep_assoc
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ e₃ : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension.Equiv
      ((e₁.baerSumRep e₂).baerSumRep e₃)
      (e₁.baerSumRep (e₂.baerSumRep e₃)) := by
  let leftFirst :
      (↥(e₁.baerTripleFiber e₂ e₃) ⧸
          RingHom.ker (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃).toRingHom) ≃ₐ[k]
        ↥((e₁.baerSumRep e₂).baerSumRep e₃).E :=
    Ideal.quotientKerAlgEquivOfSurjective (f := e₁.baerTripleLeftMap e₂ e₃)
      (FramedSquareZeroExtension.baerTripleLeftMap_surjective e₁ e₂ e₃)
  let rightFirst :
      (↥(e₁.baerTripleFiber e₂ e₃) ⧸
          RingHom.ker (FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃).toRingHom) ≃ₐ[k]
        ↥(e₁.baerSumRep (e₂.baerSumRep e₃)).E :=
    Ideal.quotientKerAlgEquivOfSurjective (f := e₁.baerTripleRightMap e₂ e₃)
      (FramedSquareZeroExtension.baerTripleRightMap_surjective e₁ e₂ e₃)
  let leftIso :
      (↥(e₁.baerTripleFiber e₂ e₃) ⧸ e₁.baerTripleIdeal e₂ e₃) ≃ₐ[k]
        ↥((e₁.baerSumRep e₂).baerSumRep e₃).E :=
    (Ideal.quotientEquivAlgOfEq k
      (FramedSquareZeroExtension.baerTripleLeftMap_ker e₁ e₂ e₃).symm).trans leftFirst
  let rightIso :
      (↥(e₁.baerTripleFiber e₂ e₃) ⧸ e₁.baerTripleIdeal e₂ e₃) ≃ₐ[k]
        ↥(e₁.baerSumRep (e₂.baerSumRep e₃)).E :=
    (Ideal.quotientEquivAlgOfEq k
      (FramedSquareZeroExtension.baerTripleRightMap_ker e₁ e₂ e₃).symm).trans rightFirst
  let assocAlgEquiv :
      ↥((e₁.baerSumRep e₂).baerSumRep e₃).E ≃ₐ[k]
        ↥(e₁.baerSumRep (e₂.baerSumRep e₃)).E :=
    leftIso.symm.trans rightIso
  let assocIso : ((e₁.baerSumRep e₂).baerSumRep e₃).E ≅
      (e₁.baerSumRep (e₂.baerSumRep e₃)).E :=
    CommAlgCat.isoMk assocAlgEquiv
  have hleft (t : ↥(e₁.baerTripleFiber e₂ e₃)) :
      leftIso (Ideal.Quotient.mk (e₁.baerTripleIdeal e₂ e₃) t) =
        FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t := by
    change (Ideal.quotientKerAlgEquivOfSurjective (f := e₁.baerTripleLeftMap e₂ e₃)
      (e₁.baerTripleLeftMap_surjective e₂ e₃))
        ((Ideal.quotientEquivAlgOfEq k
          (e₁.baerTripleLeftMap_ker e₂ e₃).symm)
            (Ideal.Quotient.mk (e₁.baerTripleIdeal e₂ e₃) t)) = _
    rw [Ideal.quotientEquivAlgOfEq_mk]
    exact Ideal.quotientKerAlgEquivOfSurjective_mk (f := e₁.baerTripleLeftMap e₂ e₃)
      (e₁.baerTripleLeftMap_surjective e₂ e₃) t
  have hright (t : ↥(e₁.baerTripleFiber e₂ e₃)) :
      rightIso (Ideal.Quotient.mk (e₁.baerTripleIdeal e₂ e₃) t) =
        FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ t := by
    change (Ideal.quotientKerAlgEquivOfSurjective (f := e₁.baerTripleRightMap e₂ e₃)
      (e₁.baerTripleRightMap_surjective e₂ e₃))
        ((Ideal.quotientEquivAlgOfEq k
          (e₁.baerTripleRightMap_ker e₂ e₃).symm)
            (Ideal.Quotient.mk (e₁.baerTripleIdeal e₂ e₃) t)) = _
    rw [Ideal.quotientEquivAlgOfEq_mk]
    exact Ideal.quotientKerAlgEquivOfSurjective_mk (f := e₁.baerTripleRightMap e₂ e₃)
      (e₁.baerTripleRightMap_surjective e₂ e₃) t
  have hassoc (t : ↥(e₁.baerTripleFiber e₂ e₃)) :
      assocAlgEquiv (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t) =
        FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ t := by
    change rightIso (leftIso.symm (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t)) = _
    rw [← hleft t, leftIso.symm_apply_apply, hright t]
  have hproj : assocIso.hom ≫ (e₁.baerSumRep (e₂.baerSumRep e₃)).proj =
      ((e₁.baerSumRep e₂).baerSumRep e₃).proj := by
    ext x
    obtain ⟨t, ht⟩ := FramedSquareZeroExtension.baerTripleLeftMap_surjective e₁ e₂ e₃ x
    calc
      (e₁.baerSumRep (e₂.baerSumRep e₃)).proj.hom
          (assocIso.hom.hom x) =
        (e₁.baerSumRep (e₂.baerSumRep e₃)).proj.hom
          (assocIso.hom.hom (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t)) :=
            congrArg (fun y =>
              (e₁.baerSumRep (e₂.baerSumRep e₃)).proj.hom
                (assocIso.hom.hom y)) ht.symm
      _ = (e₁.baerSumRep (e₂.baerSumRep e₃)).proj.hom
          (FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ t) :=
        congrArg (e₁.baerSumRep (e₂.baerSumRep e₃)).proj.hom (hassoc t)
      _ = e₁.baerTripleProj e₂ e₃ t :=
        FramedSquareZeroExtension.baerTripleRightMap_proj e₁ e₂ e₃ t
      _ = ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom
          (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t) :=
        (FramedSquareZeroExtension.baerTripleLeftMap_proj e₁ e₂ e₃ t).symm
      _ = ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom x :=
        congrArg ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom ht
  refine ⟨assocIso, hproj, ?_⟩
  intro x hx
  obtain ⟨t, ht⟩ := FramedSquareZeroExtension.baerTripleLeftMap_surjective e₁ e₂ e₃ x.val
  have hx0 : ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom x.val = 0 := by
    have h : x.val ∈ RingHom.ker
        ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom.toRingHom := by
      rw [← ((e₁.baerSumRep e₂).baerSumRep e₃).ker_eq]
      exact x.property
    exact RingHom.mem_ker.mp h
  have ht0 : e₁.baerTripleProj e₂ e₃ t = 0 := by
    calc
      _ = ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom
          (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t) :=
        (FramedSquareZeroExtension.baerTripleLeftMap_proj e₁ e₂ e₃ t).symm
      _ = ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom x.val :=
        congrArg ((e₁.baerSumRep e₂).baerSumRep e₃).proj.hom ht
      _ = 0 := hx0
  let z : ↥(RingHom.ker (e₁.baerTripleProj e₂ e₃).toRingHom) := ⟨t, ht0⟩
  have hmap : assocIso.hom.hom x.val = FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ t := by
    calc
      _ = assocIso.hom.hom (FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t) :=
        congrArg assocIso.hom.hom ht.symm
      _ = _ := hassoc t
  have hrmem : FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ t ∈
      (e₁.baerSumRep (e₂.baerSumRep e₃)).ker := by
    rw [← hmap]
    exact hx
  have htarget :
      (⟨assocIso.hom.hom x.val, hx⟩ :
        ↥(e₁.baerSumRep (e₂.baerSumRep e₃)).ker) =
      ⟨FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ t, hrmem⟩ := by
    apply Subtype.ext
    exact hmap
  have hlmem : FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t ∈
      ((e₁.baerSumRep e₂).baerSumRep e₃).ker := by
    rw [ht]
    exact x.property
  have hsource :
      (⟨FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t, hlmem⟩ :
        ↥((e₁.baerSumRep e₂).baerSumRep e₃).ker) = x := by
    apply Subtype.ext
    exact ht
  calc
    (e₁.baerSumRep (e₂.baerSumRep e₃)).kerIso
        ⟨assocIso.hom.hom x.val, hx⟩ =
      (e₁.baerSumRep (e₂.baerSumRep e₃)).kerIso
        ⟨FramedSquareZeroExtension.baerTripleRightMap e₁ e₂ e₃ t, hrmem⟩ :=
      congrArg (e₁.baerSumRep (e₂.baerSumRep e₃)).kerIso htarget
    _ = e₁.baerTripleKernelSum e₂ e₃ z :=
      FramedSquareZeroExtension.baerTripleRightMap_frame e₁ e₂ e₃ z hrmem
    _ = ((e₁.baerSumRep e₂).baerSumRep e₃).kerIso
        ⟨FramedSquareZeroExtension.baerTripleLeftMap e₁ e₂ e₃ t, hlmem⟩ :=
      (FramedSquareZeroExtension.baerTripleLeftMap_frame e₁ e₂ e₃ z hlmem).symm
    _ = ((e₁.baerSumRep e₂).baerSumRep e₃).kerIso x :=
      congrArg ((e₁.baerSumRep e₂).baerSumRep e₃).kerIso hsource

/-- Baer addition on extension classes is associative before the group
instance is installed. -/
theorem exalcommAdd_assoc (S : CommAlgCat.{u} k) (M : ModuleCat.{u} ↥S)
    (x y z : Exalcomm S M) :
    exalcommAdd S M (exalcommAdd S M x y) z =
      exalcommAdd S M x (exalcommAdd S M y z) := by
  refine Quotient.inductionOn x ?_
  intro e₁
  refine Quotient.inductionOn y ?_
  intro e₂
  refine Quotient.inductionOn z ?_
  intro e₃
  change Quotient.mk' ((e₁.baerSumRep e₂).baerSumRep e₃) =
    Quotient.mk' (e₁.baerSumRep (e₂.baerSumRep e₃))
  exact Quotient.sound (FramedSquareZeroExtension.Equiv.baerSumRep_assoc e₁ e₂ e₃)

end CommAlgCat
