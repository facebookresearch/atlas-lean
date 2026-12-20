/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua, Avocado
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerFiber
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Equiv
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Baer addition of framed commutative square-zero extensions

The sum is the fibre algebra modulo the anti-diagonal framed kernel.
The quotient projection is surjective, its kernel is square-zero, and the
descended framing adds the two coefficient coordinates. The construction
preserves framed equivalences and gives addition on extension classes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-- The anti-diagonal ideal in the binary fiber: a kernel pair belongs to
it precisely when the sum of its two framed coordinates is zero. -/
noncomputable def FramedSquareZeroExtension.baerIdeal
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) : Ideal ↥(e₁.baerFiber e₂) := by
  letI := (e₁.baerFiberKernelAddEquiv e₂).module ↥S
  exact
    { carrier := {x | ∃ hx : e₁.baerFiberProj e₂ x = 0,
        e₁.baerFiberKernelSum e₂ ⟨x, hx⟩ = 0}
      zero_mem' := by
        refine ⟨map_zero (e₁.baerFiberProj e₂), ?_⟩
        change e₁.baerFiberKernelSum e₂ 0 = 0
        exact map_zero _
      add_mem' := by
        intro x y hx hy
        obtain ⟨hx, hsumx⟩ := hx
        obtain ⟨hy, hsumy⟩ := hy
        refine ⟨by rw [map_add, hx, hy, add_zero], ?_⟩
        change e₁.baerFiberKernelSum e₂
          (⟨x, hx⟩ + ⟨y, hy⟩) = 0
        rw [map_add, hsumx, hsumy, add_zero]
      smul_mem' := by
        intro a x hx
        obtain ⟨hx, hsum⟩ := hx
        refine ⟨by rw [smul_eq_mul, map_mul, hx, mul_zero], ?_⟩
        change e₁.baerFiberKernelSum e₂
          ⟨a * x, FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a ⟨x, hx⟩⟩ = 0
        rw [e₁.baerFiberKernelSum_mul e₂ a ⟨x, hx⟩, hsum, smul_zero] }

/-- The defining two equations for membership in the Baer ideal. -/
@[simp]
theorem FramedSquareZeroExtension.mem_baerIdeal
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (x : ↥(e₁.baerFiber e₂)) :
    x ∈ e₁.baerIdeal e₂ ↔
      ∃ hx : e₁.baerFiberProj e₂ x = 0,
        e₁.baerFiberKernelSum e₂ ⟨x, hx⟩ = 0 :=
  Iff.rfl

/-- The Baer ideal lies in the kernel of the common projection. -/
theorem FramedSquareZeroExtension.baerIdeal_le_ker
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    e₁.baerIdeal e₂ ≤ RingHom.ker (e₁.baerFiberProj e₂).toRingHom := by
  intro x hx
  obtain ⟨hx, _⟩ := (e₁.mem_baerIdeal e₂ x).mp hx
  exact hx

/-- The defining total-zero condition is exactly the anti-diagonal in the
two framed kernel coordinates. -/
theorem FramedSquareZeroExtension.mem_baerIdeal_iff_antidiagonal
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (x : ↥(e₁.baerFiber e₂)) :
    x ∈ e₁.baerIdeal e₂ ↔ ∃ m : M.carrier,
      x = ((e₁.baerFiberKernelAddEquiv e₂).symm (m, -m)).val := by
  constructor
  · intro hx
    obtain ⟨hx, hsum⟩ := (e₁.mem_baerIdeal e₂ x).mp hx
    let z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) := ⟨x, hx⟩
    let m := (e₁.baerFiberKernelAddEquiv e₂ z).1
    have hzero : (e₁.baerFiberKernelAddEquiv e₂ z).1 +
        (e₁.baerFiberKernelAddEquiv e₂ z).2 = 0 :=
      (e₁.baerFiberKernelSum_apply e₂ z).symm.trans hsum
    have hneg : (e₁.baerFiberKernelAddEquiv e₂ z).2 = -m := by
      calc
        _ = 0 + (e₁.baerFiberKernelAddEquiv e₂ z).2 :=
          (zero_add _).symm
        _ = (-m + m) + (e₁.baerFiberKernelAddEquiv e₂ z).2 :=
          congrArg (fun a : M.carrier => a +
            (e₁.baerFiberKernelAddEquiv e₂ z).2) (neg_add_cancel m).symm
        _ = -m + (m + (e₁.baerFiberKernelAddEquiv e₂ z).2) :=
          add_assoc _ _ _
        _ = -m + 0 := congrArg (fun a : M.carrier => -m + a) hzero
        _ = -m := add_zero _
    have hpair : e₁.baerFiberKernelAddEquiv e₂ z = (m, -m) :=
      Prod.ext rfl hneg
    have hz : z = (e₁.baerFiberKernelAddEquiv e₂).symm (m, -m) :=
      (e₁.baerFiberKernelAddEquiv e₂).eq_symm_apply.mpr hpair
    exact ⟨m, congrArg Subtype.val hz⟩
  · rintro ⟨m, rfl⟩
    let z := (e₁.baerFiberKernelAddEquiv e₂).symm (m, -m)
    refine (e₁.mem_baerIdeal e₂ z.val).mpr ⟨z.property, ?_⟩
    change e₁.baerFiberKernelSum e₂ z = 0
    calc
      _ = (e₁.baerFiberKernelAddEquiv e₂ z).1 +
          (e₁.baerFiberKernelAddEquiv e₂ z).2 :=
        e₁.baerFiberKernelSum_apply e₂ z
      _ = m + -m :=
        congrArg (fun a : M.carrier × M.carrier => a.1 + a.2)
          ((e₁.baerFiberKernelAddEquiv e₂).apply_symm_apply (m, -m))
      _ = 0 := add_neg_cancel _

/-- The total algebra of the binary Baer representative is the explicit
fiber quotient by the anti-diagonal ideal. -/
noncomputable def FramedSquareZeroExtension.baerQuotient
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) : CommAlgCat.{u} k :=
  CommAlgCat.of k (↥(e₁.baerFiber e₂) ⧸ e₁.baerIdeal e₂)

/-- The common projection descends to the explicit Baer quotient. -/
noncomputable def FramedSquareZeroExtension.baerQuotientProj
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) : e₁.baerQuotient e₂ ⟶ S :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ (e₁.baerIdeal e₂)
    (e₁.baerFiberProj e₂) (fun _ hx => e₁.baerIdeal_le_ker e₂ hx))

/-- The descended projection evaluates on quotient representatives through
the same common fiber projection. -/
@[simp]
theorem FramedSquareZeroExtension.baerQuotientProj_mk
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (x : ↥(e₁.baerFiber e₂)) :
    (e₁.baerQuotientProj e₂).hom (Ideal.Quotient.mk (e₁.baerIdeal e₂) x) =
      e₁.baerFiberProj e₂ x :=
  rfl

/-- Surjectivity of the original common projection supplies a preimage in
the explicit Baer quotient. -/
theorem FramedSquareZeroExtension.baerQuotientProj_surjective
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    Function.Surjective (e₁.baerQuotientProj e₂).hom := by
  intro s
  obtain ⟨x, hx⟩ := e₁.baerFiberProj_surjective e₂ s
  exact ⟨Ideal.Quotient.mk (e₁.baerIdeal e₂) x, hx⟩

/-- Quotienting the fiber sends its original kernel to the kernel of the
descended projection, as an additive homomorphism. -/
noncomputable def FramedSquareZeroExtension.baerKernelMap
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    @AddMonoidHom
      ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)
      ↥(RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom)
      ((inferInstance : AddGroup
        ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom))).toSubNegMonoid.toAddZeroClass.toAddZero
      ((inferInstance : AddGroup
        ↥(RingHom.ker
          (e₁.baerQuotientProj e₂).hom.toRingHom))).toSubNegMonoid.toAddZeroClass.toAddZero where
  toFun x :=
    ⟨Ideal.Quotient.mk (e₁.baerIdeal e₂) x.val, x.property⟩
  map_zero' := Subtype.ext (map_zero (Ideal.Quotient.mk (e₁.baerIdeal e₂)))
  map_add' x y :=
    Subtype.ext (map_add (Ideal.Quotient.mk (e₁.baerIdeal e₂)) x.val y.val)

/-- The kernel map is the literal quotient map on its representatives. -/
@[simp]
theorem FramedSquareZeroExtension.baerKernelMap_apply
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    (e₁.baerKernelMap e₂ x).val =
      Ideal.Quotient.mk (e₁.baerIdeal e₂) x.val :=
  rfl

/-- Every element of the quotient kernel has an original kernel lift. -/
theorem FramedSquareZeroExtension.baerKernelMap_surjective
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    Function.Surjective (e₁.baerKernelMap e₂) := by
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective k (e₁.baerIdeal e₂) y.val
  have hx0 : e₁.baerFiberProj e₂ x = 0 := by
    calc
      _ = (e₁.baerQuotientProj e₂).hom
          (Ideal.Quotient.mk (e₁.baerIdeal e₂) x) :=
        (e₁.baerQuotientProj_mk e₂ x).symm
      _ = (e₁.baerQuotientProj e₂).hom y.val :=
        congrArg (e₁.baerQuotientProj e₂).hom hx
      _ = 0 := y.property
  exact ⟨⟨x, hx0⟩, Subtype.ext hx⟩

/-- The quotient kernel map kills exactly the total-zero framed coordinates. -/
theorem FramedSquareZeroExtension.baerKernelMap_eq_zero_iff
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁.baerKernelMap e₂ x = 0 ↔ e₁.baerFiberKernelSum e₂ x = 0 := by
  constructor
  · intro hx
    have hxval : Ideal.Quotient.mk (e₁.baerIdeal e₂) x.val = 0 :=
      congrArg Subtype.val hx
    have hxmem : x.val ∈ e₁.baerIdeal e₂ :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hxval
    obtain ⟨hx0, hsum⟩ := (e₁.mem_baerIdeal e₂ x.val).mp hxmem
    exact hsum
  · intro hx
    apply Subtype.ext
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      ((e₁.mem_baerIdeal e₂ x.val).mpr ⟨x.property, hx⟩)

/-- The additive map underlying the locally linear total framed coordinate. -/
noncomputable def FramedSquareZeroExtension.baerFiberKernelSumAddHom
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    @AddMonoidHom
      ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) M.carrier
      ((inferInstance : AddGroup
        ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom))).toSubNegMonoid.toAddZeroClass.toAddZero
      M.isAddCommGroup.toAddZeroClass.toAddZero where
  toFun x := (e₁.baerFiberKernelAddEquiv e₂ x).1 +
    (e₁.baerFiberKernelAddEquiv e₂ x).2
  map_zero' := by
    rw [(e₁.baerFiberKernelAddEquiv e₂).map_zero]
    exact add_zero 0
  map_add' x y := by
    rw [(e₁.baerFiberKernelAddEquiv e₂).map_add]
    change
      ((e₁.baerFiberKernelAddEquiv e₂ x).1 +
          (e₁.baerFiberKernelAddEquiv e₂ y).1) +
        ((e₁.baerFiberKernelAddEquiv e₂ x).2 +
          (e₁.baerFiberKernelAddEquiv e₂ y).2) =
      ((e₁.baerFiberKernelAddEquiv e₂ x).1 +
          (e₁.baerFiberKernelAddEquiv e₂ x).2) +
        ((e₁.baerFiberKernelAddEquiv e₂ y).1 +
          (e₁.baerFiberKernelAddEquiv e₂ y).2)
    abel

/-- The additive quotient map and the total framed coordinate have the same
kernel. -/
theorem FramedSquareZeroExtension.baerKernelMap_ker
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    (e₁.baerKernelMap e₂).ker =
      (FramedSquareZeroExtension.baerFiberKernelSumAddHom e₁ e₂).ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  change e₁.baerKernelMap e₂ x = 0 ↔ e₁.baerFiberKernelSum e₂ x = 0
  exact e₁.baerKernelMap_eq_zero_iff e₂ x

/-- Identify the kernel of the explicit Baer quotient with the coefficient
module using the two additive first-isomorphism maps with the same kernel. -/
noncomputable def FramedSquareZeroExtension.baerKernelAddEquiv
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    ↥(RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom) ≃+ M.carrier := by
  let β := e₁.baerKernelMap e₂
  let σ := FramedSquareZeroExtension.baerFiberKernelSumAddHom e₁ e₂
  have hβ : Function.Surjective β := e₁.baerKernelMap_surjective e₂
  have hσ : Function.Surjective σ := by
    intro m
    obtain ⟨x, hx⟩ := e₁.baerFiberKernelSum_surjective e₂ m
    refine ⟨x, ?_⟩
    change e₁.baerFiberKernelSum e₂ x = m
    exact hx
  let eβ := QuotientAddGroup.quotientKerEquivOfSurjective β
    hβ
  let eσ := QuotientAddGroup.quotientKerEquivOfSurjective σ
    hσ
  exact eβ.symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq
      (FramedSquareZeroExtension.baerKernelMap_ker e₁ e₂)).trans eσ)

/-- On the image of an original kernel pair, the quotient framing is the
sum of its two original framings. -/
theorem FramedSquareZeroExtension.baerKernelAddEquiv_map
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁.baerKernelAddEquiv e₂ (e₁.baerKernelMap e₂ x) =
      e₁.baerFiberKernelSum e₂ x := by
  let β := e₁.baerKernelMap e₂
  let σ := FramedSquareZeroExtension.baerFiberKernelSumAddHom e₁ e₂
  have hβ : Function.Surjective β := e₁.baerKernelMap_surjective e₂
  have hσ : Function.Surjective σ := by
    intro m
    obtain ⟨x, hx⟩ := e₁.baerFiberKernelSum_surjective e₂ m
    refine ⟨x, ?_⟩
    change e₁.baerFiberKernelSum e₂ x = m
    exact hx
  let eβ := QuotientAddGroup.quotientKerEquivOfSurjective β
    hβ
  let eσ := QuotientAddGroup.quotientKerEquivOfSurjective σ
    hσ
  change eσ (QuotientAddGroup.quotientAddEquivOfEq
      (FramedSquareZeroExtension.baerKernelMap_ker e₁ e₂) (eβ.symm (β x))) = σ x
  have hx : eβ (QuotientAddGroup.mk x) = β x := rfl
  rw [← hx, eβ.symm_apply_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

/-- Transport the coefficient action through the actual additive kernel
framing. This module structure stays local to the Baer construction. -/
noncomputable def FramedSquareZeroExtension.baerKernelLinearEquiv
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    letI := (e₁.baerKernelAddEquiv e₂).module ↥S
    ↥(RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom) ≃ₗ[↥S] M.carrier :=
  (e₁.baerKernelAddEquiv e₂).linearEquiv ↥S

/-- Under the descended framing, multiplication by a quotient lift is the
coefficient action through its projection to the base algebra. -/
theorem FramedSquareZeroExtension.baerKernelAddEquiv_mul
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) (a : ↥(e₁.baerQuotient e₂))
    (x : ↥(RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom))
    (h : a * x.val ∈ RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom) :
    e₁.baerKernelAddEquiv e₂ ⟨a * x.val, h⟩ =
      (e₁.baerQuotientProj e₂).hom a • (e₁.baerKernelAddEquiv e₂ x) := by
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mkₐ_surjective k (e₁.baerIdeal e₂) a
  obtain ⟨x₀, hx₀⟩ := e₁.baerKernelMap_surjective e₂ x
  let z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) :=
    ⟨a₀ * x₀.val, FramedSquareZeroExtension.baerFiber_mul_kernel_mem e₁ e₂ a₀ x₀⟩
  have hx₀val : (Ideal.Quotient.mkₐ k (e₁.baerIdeal e₂)) x₀.val = x.val := by
    exact congrArg Subtype.val hx₀
  have hβ : e₁.baerKernelMap e₂ z = ⟨a * x.val, h⟩ := by
    apply Subtype.ext
    change (Ideal.Quotient.mkₐ k (e₁.baerIdeal e₂)) (a₀ * x₀.val) =
      a * x.val
    rw [map_mul, ha₀, hx₀val]
    rfl
  have ha : e₁.baerFiberProj e₂ a₀ = (e₁.baerQuotientProj e₂).hom a :=
    (e₁.baerQuotientProj_mk e₂ a₀).symm.trans
      (congrArg (e₁.baerQuotientProj e₂).hom ha₀)
  calc
    _ = e₁.baerKernelAddEquiv e₂ (e₁.baerKernelMap e₂ z) :=
      congrArg (e₁.baerKernelAddEquiv e₂) hβ.symm
    _ = e₁.baerFiberKernelSum e₂ z := e₁.baerKernelAddEquiv_map e₂ z
    _ = (e₁.baerFiberProj e₂ a₀) • (e₁.baerFiberKernelSum e₂ x₀) :=
      e₁.baerFiberKernelSum_mul e₂ a₀ x₀
    _ = (e₁.baerQuotientProj e₂).hom a • (e₁.baerKernelAddEquiv e₂ x) := by
      rw [ha, ← e₁.baerKernelAddEquiv_map e₂ x₀, hx₀]

/-- The local kernel module structure is the canonical action obtained by
multiplication by any lift of a base scalar. -/
theorem FramedSquareZeroExtension.baerKernel_smul_eq_lift_mul
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    letI := (e₁.baerKernelAddEquiv e₂).module ↥S
    ∀ (s : ↥S)
      (x : ↥(RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom))
      (a : ↥(e₁.baerQuotient e₂)),
      (e₁.baerQuotientProj e₂).hom a = s →
        ((s • x : ↥(RingHom.ker
          (e₁.baerQuotientProj e₂).hom.toRingHom)) : ↥(e₁.baerQuotient e₂)) =
            a * x.val := by
  letI := (e₁.baerKernelAddEquiv e₂).module ↥S
  intro s x a ha
  have h : a * x.val ∈ RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom := by
    rw [RingHom.mem_ker, map_mul]
    have hx : (e₁.baerQuotientProj e₂).hom x.val = 0 := x.property
    change (e₁.baerQuotientProj e₂).hom.toRingHom x.val = 0 at hx
    rw [hx, mul_zero]
  have heq : s • x = (⟨a * x.val, h⟩ :
      ↥(RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom)) := by
    apply (e₁.baerKernelAddEquiv e₂).injective
    calc
      _ = s • (e₁.baerKernelAddEquiv e₂ x) :=
        (e₁.baerKernelLinearEquiv e₂).map_smul s x
      _ = e₁.baerKernelAddEquiv e₂ ⟨a * x.val, h⟩ := by
        rw [← ha]
        exact (e₁.baerKernelAddEquiv_mul e₂ a x h).symm
  exact congrArg Subtype.val heq

/-- Both coordinates of a product of fiber-kernel elements vanish in the
original square-zero ideals. -/
theorem FramedSquareZeroExtension.baerFiberKernel_mul_eq_zero
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M)
    (x y : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    x.val * y.val = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · have h := Ideal.mul_mem_mul
      (FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ x)
      (FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ y)
    rw [e₁.sqZero] at h
    exact Ideal.mem_bot.mp h
  · have h := Ideal.mul_mem_mul
      (FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ x)
      (FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ y)
    rw [e₂.sqZero] at h
    exact Ideal.mem_bot.mp h

/-- Products of quotient-kernel elements vanish after lifting them to the
original binary fiber kernel. -/
theorem FramedSquareZeroExtension.baerQuotientKernel_mul_eq_zero
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M)
    (x y : ↥(RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom)) :
    x.val * y.val = 0 := by
  obtain ⟨x, rfl⟩ := e₁.baerKernelMap_surjective e₂ x
  obtain ⟨y, rfl⟩ := e₁.baerKernelMap_surjective e₂ y
  change Ideal.Quotient.mk (e₁.baerIdeal e₂) x.val *
    Ideal.Quotient.mk (e₁.baerIdeal e₂) y.val = 0
  rw [← map_mul, FramedSquareZeroExtension.baerFiberKernel_mul_eq_zero e₁ e₂ x y, map_zero]

/-- The descended projection has a square-zero kernel, as required for an
actual square-zero algebra extension. -/
theorem FramedSquareZeroExtension.baerQuotientKernel_sqZero
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom *
        RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom = ⊥ := by
  apply le_antisymm ?_ bot_le
  refine Ideal.mul_le.mpr ?_
  intro x hx y hy
  exact Ideal.mem_bot.mpr
    (e₁.baerQuotientKernel_mul_eq_zero e₂ ⟨x, hx⟩ ⟨y, hy⟩)

/-- The binary Baer representative is the fiber quotient by the
anti-diagonal kernel, with the descended total framing and its canonical
lift action. Every field is constructed from the two given extensions. -/
noncomputable def FramedSquareZeroExtension.baerSumRep
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) : FramedSquareZeroExtension S M := by
  letI := (e₁.baerKernelAddEquiv e₂).module ↥S
  exact
    { E := e₁.baerQuotient e₂
      proj := e₁.baerQuotientProj e₂
      ker := RingHom.ker (e₁.baerQuotientProj e₂).hom.toRingHom
      proj_surj := e₁.baerQuotientProj_surjective e₂
      ker_eq := rfl
      sqZero := e₁.baerQuotientKernel_sqZero e₂
      kerMod := inferInstance
      smul_eq_lift_mul := e₁.baerKernel_smul_eq_lift_mul e₂
      kerIso := e₁.baerKernelLinearEquiv e₂ }

/-- The framing on the Baer representative sends an original kernel pair
to the sum of the two original coefficient framings. -/
theorem FramedSquareZeroExtension.baerSumRep_kerIso_map
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    (e₁.baerSumRep e₂).kerIso (e₁.baerKernelMap e₂ x) =
      (e₁.baerFiberKernelAddEquiv e₂ x).1 +
        (e₁.baerFiberKernelAddEquiv e₂ x).2 :=
  (e₁.baerKernelAddEquiv_map e₂ x).trans
    (e₁.baerFiberKernelSum_apply e₂ x)

/-- Framed equivalences of both inputs induce a framed equivalence of their
binary Baer representatives. The product equivalence restricts to the literal
fibers, carries the anti-diagonal ideal onto the target anti-diagonal ideal,
and therefore descends to the quotient extensions. -/
theorem FramedSquareZeroExtension.Equiv.baerSumRep
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    {e₁ e₁' e₂ e₂' : FramedSquareZeroExtension S M}
    (h₁ : FramedSquareZeroExtension.Equiv e₁ e₁')
    (h₂ : FramedSquareZeroExtension.Equiv e₂ e₂') :
    FramedSquareZeroExtension.Equiv (e₁.baerSumRep e₂) (e₁'.baerSumRep e₂') := by
  obtain ⟨φ₁, hφ₁, hker₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, hker₂⟩ := h₂
  let ψ₁ : ↥e₁.E ≃ₐ[k] ↥e₁'.E := CommAlgCat.algEquivOfIso φ₁
  let ψ₂ : ↥e₂.E ≃ₐ[k] ↥e₂'.E := CommAlgCat.algEquivOfIso φ₂
  have hproj₁ (x : ↥e₁.E) :
      e₁'.proj.hom (ψ₁ x) = e₁.proj.hom x := by
    have h := congrArg (fun f : e₁.E ⟶ S => f.hom x) hφ₁
    simpa [ψ₁] using h
  have hproj₂ (x : ↥e₂.E) :
      e₂'.proj.hom (ψ₂ x) = e₂.proj.hom x := by
    have h := congrArg (fun f : e₂.E ⟶ S => f.hom x) hφ₂
    simpa [ψ₂] using h
  have hproj₁_inv (x : ↥e₁'.E) :
      e₁.proj.hom (ψ₁.symm x) = e₁'.proj.hom x := by
    simpa [ψ₁] using (hproj₁ (ψ₁.symm x)).symm
  have hproj₂_inv (x : ↥e₂'.E) :
      e₂.proj.hom (ψ₂.symm x) = e₂'.proj.hom x := by
    simpa [ψ₂] using (hproj₂ (ψ₂.symm x)).symm
  let ψ : (↥e₁.E × ↥e₂.E) ≃ₐ[k] (↥e₁'.E × ↥e₂'.E) :=
    AlgEquiv.prodCongr ψ₁ ψ₂
  let f : ↥(e₁.baerFiber e₂) →ₐ[k] ↥(e₁'.baerFiber e₂') :=
    (ψ.toAlgHom.comp (e₁.baerFiber e₂).val).codRestrict
      (e₁'.baerFiber e₂') (fun x => by
        change e₁'.proj.hom (ψ₁ x.val.1) = e₂'.proj.hom (ψ₂ x.val.2)
        exact (hproj₁ x.val.1).trans
          (x.property.trans (hproj₂ x.val.2).symm))
  let g : ↥(e₁'.baerFiber e₂') →ₐ[k] ↥(e₁.baerFiber e₂) :=
    (ψ.symm.toAlgHom.comp (e₁'.baerFiber e₂').val).codRestrict
      (e₁.baerFiber e₂) (fun x => by
        change e₁.proj.hom (ψ₁.symm x.val.1) =
          e₂.proj.hom (ψ₂.symm x.val.2)
        exact (hproj₁_inv x.val.1).trans
          (x.property.trans (hproj₂_inv x.val.2).symm))
  have hfg : f.comp g = AlgHom.id k ↥(e₁'.baerFiber e₂') := by
    ext x <;> simp [f, g, ψ, ψ₁, ψ₂]
  have hgf : g.comp f = AlgHom.id k ↥(e₁.baerFiber e₂) := by
    ext x <;> simp [f, g, ψ, ψ₁, ψ₂]
  let ε : ↥(e₁.baerFiber e₂) ≃ₐ[k] ↥(e₁'.baerFiber e₂') :=
    AlgEquiv.ofAlgHom f g hfg hgf
  have hεproj (x : ↥(e₁.baerFiber e₂)) :
      e₁'.baerFiberProj e₂' (ε x) = e₁.baerFiberProj e₂ x := by
    change e₁'.proj.hom (ψ₁ x.val.1) = e₁.proj.hom x.val.1
    exact hproj₁ x.val.1
  let kerMap
      (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
      ↥(RingHom.ker (e₁'.baerFiberProj e₂').toRingHom) :=
    ⟨ε x.val, (hεproj x.val).trans x.property⟩
  have hcoords
      (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
      e₁'.baerFiberKernelAddEquiv e₂' (kerMap x) =
        e₁.baerFiberKernelAddEquiv e₂ x := by
    apply Prod.ext
    · exact hker₁
        ⟨x.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ x⟩
        (FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁' e₂' (kerMap x))
    · exact hker₂
        ⟨x.val.val.2, FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ x⟩
        (FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁' e₂' (kerMap x))
  have hsum
      (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
      e₁'.baerFiberKernelSum e₂' (kerMap x) =
        e₁.baerFiberKernelSum e₂ x := by
    rw [e₁'.baerFiberKernelSum_apply, e₁.baerFiberKernelSum_apply,
      hcoords x]
  have hideal_forward (x : ↥(e₁.baerFiber e₂))
      (hx : x ∈ e₁.baerIdeal e₂) : ε x ∈ e₁'.baerIdeal e₂' := by
    obtain ⟨hx0, hsum0⟩ := (e₁.mem_baerIdeal e₂ x).mp hx
    let z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) := ⟨x, hx0⟩
    refine (e₁'.mem_baerIdeal e₂' (ε x)).mpr
      ⟨(hεproj x).trans hx0, ?_⟩
    change e₁'.baerFiberKernelSum e₂' (kerMap z) = 0
    exact (hsum z).trans hsum0
  have hideal_backward (y : ↥(e₁'.baerFiber e₂'))
      (hy : y ∈ e₁'.baerIdeal e₂') : ε.symm y ∈ e₁.baerIdeal e₂ := by
    obtain ⟨hy0, hsum0⟩ := (e₁'.mem_baerIdeal e₂' y).mp hy
    let x : ↥(e₁.baerFiber e₂) := ε.symm y
    have hxy : ε x = y := ε.apply_symm_apply y
    have hx0 : e₁.baerFiberProj e₂ x = 0 := by
      have hp := hεproj x
      rw [hxy] at hp
      exact hp.symm.trans hy0
    let z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) := ⟨x, hx0⟩
    have hz : kerMap z =
        (⟨y, hy0⟩ : ↥(RingHom.ker
          (e₁'.baerFiberProj e₂').toRingHom)) := by
      apply Subtype.ext
      exact hxy
    refine (e₁.mem_baerIdeal e₂ x).mpr ⟨hx0, ?_⟩
    have hs := hsum z
    rw [hz] at hs
    exact hs.symm.trans hsum0
  have hIdeal : e₁'.baerIdeal e₂' =
      (e₁.baerIdeal e₂).map ε.toRingEquiv.toRingHom := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective ε.toRingEquiv.toRingHom ε.surjective]
    constructor
    · intro hy
      exact ⟨ε.symm y, hideal_backward y hy, ε.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      exact hideal_forward x hx
  let qEquiv :
      (↥(e₁.baerFiber e₂) ⧸ e₁.baerIdeal e₂) ≃ₐ[k]
        (↥(e₁'.baerFiber e₂') ⧸ e₁'.baerIdeal e₂') :=
    Ideal.quotientEquivAlg (e₁.baerIdeal e₂) (e₁'.baerIdeal e₂') ε hIdeal
  let qIso : e₁.baerQuotient e₂ ≅ e₁'.baerQuotient e₂' :=
    CommAlgCat.isoMk qEquiv
  have hqmk (x : ↥(e₁.baerFiber e₂)) :
      qIso.hom.hom (Ideal.Quotient.mk (e₁.baerIdeal e₂) x) =
        Ideal.Quotient.mk (e₁'.baerIdeal e₂') (ε x) := by
    rfl
  have hqproj : qIso.hom ≫ e₁'.baerQuotientProj e₂' =
      e₁.baerQuotientProj e₂ := by
    ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (e₁.baerIdeal e₂) z
    change (e₁'.baerQuotientProj e₂').hom
        (qIso.hom.hom (Ideal.Quotient.mk (e₁.baerIdeal e₂) x)) =
      (e₁.baerQuotientProj e₂).hom
        (Ideal.Quotient.mk (e₁.baerIdeal e₂) x)
    rw [hqmk, e₁'.baerQuotientProj_mk,
      e₁.baerQuotientProj_mk]
    exact hεproj x
  have hqmap
      (z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
      qIso.hom.hom (e₁.baerKernelMap e₂ z).val =
        (e₁'.baerKernelMap e₂' (kerMap z)).val := by
    exact hqmk z.val
  refine ⟨qIso, hqproj, ?_⟩
  intro x hx
  obtain ⟨z, hz⟩ := e₁.baerKernelMap_surjective e₂ x
  subst x
  let z' := kerMap z
  have hsub :
      (⟨qIso.hom.hom (e₁.baerKernelMap e₂ z).val, hx⟩ :
        ↥(e₁'.baerSumRep e₂').ker) = e₁'.baerKernelMap e₂' z' := by
    apply Subtype.ext
    exact hqmap z
  calc
    (e₁'.baerSumRep e₂').kerIso
        ⟨qIso.hom.hom (e₁.baerKernelMap e₂ z).val, hx⟩ =
        (e₁'.baerSumRep e₂').kerIso (e₁'.baerKernelMap e₂' z') :=
      congrArg (e₁'.baerSumRep e₂').kerIso hsub
    _ = (e₁'.baerFiberKernelAddEquiv e₂' z').1 +
        (e₁'.baerFiberKernelAddEquiv e₂' z').2 :=
      e₁'.baerSumRep_kerIso_map e₂' z'
    _ = (e₁.baerFiberKernelAddEquiv e₂ z).1 +
        (e₁.baerFiberKernelAddEquiv e₂ z).2 :=
      congrArg (fun w : M.carrier × M.carrier => w.1 + w.2) (hcoords z)
    _ = (e₁.baerSumRep e₂).kerIso (e₁.baerKernelMap e₂ z) :=
      (e₁.baerSumRep_kerIso_map e₂ z).symm

/-- Binary Baer addition on extension classes, obtained by descending the
explicit binary representative through framed extension equivalence. -/
noncomputable def exalcommAdd (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) : Exalcomm S M → Exalcomm S M → Exalcomm S M :=
  Quotient.map₂ (fun e₁ e₂ => e₁.baerSumRep e₂)
    (fun _ _ h₁ _ _ h₂ => FramedSquareZeroExtension.Equiv.baerSumRep h₁ h₂)

/-- Baer addition on classes is represented by the explicit binary fiber
quotient construction. -/
@[simp]
theorem exalcommAdd_mk (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (e₁ e₂ : FramedSquareZeroExtension S M) :
    exalcommAdd S M (Quotient.mk' e₁) (Quotient.mk' e₂) =
      Quotient.mk' (e₁.baerSumRep e₂) :=
  rfl


end CommAlgCat
