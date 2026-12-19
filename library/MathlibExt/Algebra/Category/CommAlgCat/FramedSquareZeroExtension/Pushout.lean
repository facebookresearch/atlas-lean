/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutKernel
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.RelativeHom

/-!
# Coefficient pushout of a framed square-zero extension

For any S-linear map φ : M→N, the quotient of the ambient algebra E⊕N by the graph
relation (i,-φ(kerIso i)) is a framed square-zero extension of S by N. Its kernel framing
and canonical S-action are earned from the actual quotient and native cotangent module.
The original extending algebra maps to this quotient over S and induces φ on the kernel.

The new coefficients have their literal quotient inclusion. Its kernel framing is the
identity on N, so every quotient-kernel element has a unique coefficient coordinate.
No injectivity, surjectivity or flatness condition is imposed on φ or N.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
variable {M N : ModuleCat.{u} ↥S}

/-- The actual coefficient pushout, with its kernel action constructed from native cotangent. -/
def pushout (e : FramedSquareZeroExtension S M) (φ : M.carrier →ₗ[↥S] N.carrier) :
    FramedSquareZeroExtension S N :=
  ofAdditiveFraming (e.pushoutQuotientProj φ) (e.pushoutQuotientProj_surjective φ)
    (e.pushoutQuotientKernel_sqZero φ) (e.pushoutKernelAddEquiv φ)
    (e.pushoutKernelAddEquiv_smul φ)

/-- The extending algebra is the literal graph-ideal quotient. -/
@[simp]
theorem pushout_E (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) : (e.pushout φ).E = e.pushoutQuotient φ := rfl

/-- The projection is the actual descended ambient projection. -/
@[simp]
theorem pushout_proj (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    (e.pushout φ).proj = e.pushoutQuotientProj φ := rfl

/-- The kernel is the actual ring-homomorphism kernel of the quotient projection. -/
@[simp]
theorem pushout_ker (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    (e.pushout φ).ker = projectionKernel (e.pushoutQuotientProj φ) := rfl

/-- The constructed kernel framing is the earned additive quotient comparison. -/
@[simp]
theorem pushout_kerIso (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier)
    (x : ↥(projectionKernel (e.pushoutQuotientProj φ))) :
    (e.pushout φ).kerIso x = e.pushoutKernelAddEquiv φ x := rfl

/-- The kernel framing reads φ(m)+n on any ambient kernel representative. -/
@[simp]
theorem pushout_kerIso_map (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier)
    (x : ↥(projectionKernel (e.pushoutAmbientProj N))) :
    (e.pushout φ).kerIso (e.pushoutKernelMap φ x) =
      e.pushoutAmbientKernelSum φ x := by
  rw [pushout_kerIso, pushoutKernelAddEquiv_map]

/-- The literal new coefficient inclusion lies in the constructed extension kernel. -/
theorem pushoutInr_mem (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (n : N.carrier) :
    e.pushoutInr φ n ∈ (e.pushout φ).ker := by
  change (e.pushoutQuotientProj φ).hom (e.pushoutInr φ n) = 0
  exact e.pushoutInr_proj φ n

/-- The constructed kernel framing is the identity on the new coefficient inclusion. -/
@[simp]
theorem pushout_kerIso_inr (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (n : N.carrier)
    (hn : e.pushoutInr φ n ∈ (e.pushout φ).ker) :
    (e.pushout φ).kerIso ⟨e.pushoutInr φ n, hn⟩ = n := by
  have h : (⟨e.pushoutInr φ n, hn⟩ : ↥(e.pushout φ).ker) =
      e.pushoutKernelMap φ (e.pushoutAmbientKernelInr N n) := by
    apply Subtype.ext
    rfl
  rw [h, pushout_kerIso_map, pushoutAmbientKernelSum_inr]

/-- The inverse kernel framing is the literal quotient inclusion of the new coefficient. -/
@[simp]
theorem pushout_kerIso_symm_val (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (n : N.carrier) :
    ((e.pushout φ).kerIso.symm n).val = e.pushoutInr φ n := by
  have h : (e.pushout φ).kerIso.symm n =
      (⟨e.pushoutInr φ n, e.pushoutInr_mem φ n⟩ : ↥(e.pushout φ).ker) := by
    apply (e.pushout φ).kerIso.injective
    rw [LinearEquiv.apply_symm_apply, pushout_kerIso_inr]
  exact congrArg Subtype.val h

/-- The new coefficient inclusion is injective for every coefficient map φ. -/
theorem pushoutInr_injective (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) : Function.Injective (e.pushoutInr φ) := by
  intro n m h
  have hk : e.pushoutKernelMap φ (e.pushoutAmbientKernelInr N n) =
      e.pushoutKernelMap φ (e.pushoutAmbientKernelInr N m) := by
    apply Subtype.ext
    simpa only [pushoutKernelMap_val, pushoutAmbientKernelInr, pushoutInr_apply] using h
  have hn := congrArg (e.pushoutKernelAddEquiv φ) hk
  simpa only [pushoutKernelAddEquiv_inr] using hn

/-- Every actual quotient-kernel element is its new coefficient inclusion. -/
theorem pushout_kernel_eq_inr (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushout φ).ker) :
    x.val = e.pushoutInr φ ((e.pushout φ).kerIso x) := by
  have h := congrArg Subtype.val ((e.pushout φ).kerIso.symm_apply_apply x)
  rw [pushout_kerIso_symm_val] at h
  exact h.symm

/-- Equality of coefficient coordinates is equivalent to equality of actual kernel elements. -/
theorem pushout_kernel_eq_iff (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x y : ↥(e.pushout φ).ker) :
    (e.pushout φ).kerIso x = (e.pushout φ).kerIso y ↔ x = y := by
  constructor
  · intro h
    have hi := congrArg (e.pushout φ).kerIso.symm h
    simpa only [LinearEquiv.symm_apply_apply] using hi
  · rintro rfl
    rfl

/-- The quotient-kernel framing sends the original kernel inclusion through φ. -/
theorem pushoutKernelAddEquiv_inl (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥e.ker)
    (hx : (e.pushoutInl φ).hom x.val ∈ projectionKernel (e.pushoutQuotientProj φ)) :
    e.pushoutKernelAddEquiv φ ⟨(e.pushoutInl φ).hom x.val, hx⟩ = φ (e.kerIso x) := by
  let z := e.pushoutAmbientKernelInr N (φ (e.kerIso x))
  have hk : (⟨(e.pushoutInl φ).hom x.val, hx⟩ :
      ↥(projectionKernel (e.pushoutQuotientProj φ))) = e.pushoutKernelMap φ z := by
    apply Subtype.ext
    rw [pushoutKernelMap_val]
    simpa only [z, pushoutAmbientKernelInr, pushoutInr_apply] using
      e.pushoutInl_kernel φ x
  have hframe := congrArg (e.pushoutKernelAddEquiv φ) hk
  simpa only [z, pushoutKernelAddEquiv_inr] using hframe

/-- The original extension maps over S and realizes the specified coefficient map on kernels. -/
def pushoutRelativeHom (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) : RelativeHom φ e (e.pushout φ) := by
  unfold pushout ofAdditiveFraming
  refine
    { hom := e.pushoutInl φ
      comm := e.pushoutInl_proj φ
      frame := ?_ }
  intro x hx
  dsimp only [kernelLinearEquivOfLiftCompatible]
  exact pushoutKernelAddEquiv_inl e φ x hx

/-- The canonical relative map has the literal source inclusion as its algebra map. -/
@[simp]
theorem pushoutRelativeHom_hom (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    (e.pushoutRelativeHom φ).hom = e.pushoutInl φ := by
  unfold pushoutRelativeHom
  rfl

/-- The actual induced kernel map has the prescribed coefficient value in the fixed framings. -/
@[simp]
theorem pushoutRelativeHom_kernelMap_frame (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥e.ker) :
    (e.pushout φ).kerIso ((e.pushoutRelativeHom φ).kernelMap x) = φ (e.kerIso x) :=
  (e.pushoutRelativeHom φ).kernelMap_frame x

end CommAlgCat.FramedSquareZeroExtension
