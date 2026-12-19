/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyNativeQuotientComposition

/-!
# Actual family intertwiners induce native quotient isomorphisms

An ambient linear isomorphism c and a surjective selector r preserve every
original source equation and reflect every target equation of the simultaneous
kernels. This earns the exact kernel image needed by native Quotient.equiv.
The actual quotient isomorphism agrees with the native mapQ along c and
retains its original inverse representatives, without expected quotient-model inputs.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR vM vN uJ uK

variable {R : Type uR} [Ring R]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module R N]
  {J : Type uJ} {K : Type uK}

/-- **An actual ambient isomorphism and surjective selector earn exact common-kernel image.**
For a:J→End M,b:K→End N,r:K→J surjective and c:M≅N with
c a_{r(k)}=b_k c, the actual image of ⋂ker a under c equals ⋂ker b.
Preservation is the family square; inverse reflection uses surjectivity of r
and injectivity of the actual c, retaining every original operator equation.

Source: derived here.
-/
theorem familyIso_simultaneousKernel_image
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (c : M ≃ₗ[R] N) (h : ∀ k, c.toLinearMap.comp (a (r k)) = (b k).comp c.toLinearMap)
    (hr : Function.Surjective r) :
    (⨅ j, (a j).ker).map c.toLinearMap = ⨅ k, (b k).ker := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact familyIntertwiner_mem_simultaneousKernel a b r c.toLinearMap h x hx
  · intro hy
    refine ⟨c.symm y, ?_, c.apply_symm_apply y⟩
    apply (familyIntertwiner_mem_simultaneousKernel_iff a b r c.toLinearMap h hr
      c.injective (c.symm y)).mp
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using hy

/-- **The actual family isomorphism gives the native simultaneous-kernel quotient equivalence.**
For a,b,r,c,h,hr, native Quotient.equiv uses the earned exact common-kernel
image. It gives M/⋂ker a≅N/⋂ker b with the original ambient c and kernel
relations; no quotient isomorphism or invariant-kernel conclusion is assumed.

Source: derived here.
-/
def familyIsoSimultaneousKernelQuotient
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (c : M ≃ₗ[R] N) (h : ∀ k, c.toLinearMap.comp (a (r k)) = (b k).comp c.toLinearMap)
    (hr : Function.Surjective r) :
    (M ⧸ (⨅ j, (a j).ker)) ≃ₗ[R] (N ⧸ (⨅ k, (b k).ker)) :=
  Submodule.Quotient.equiv _ _ c (familyIso_simultaneousKernel_image a b r c h hr)

/-- **The actual family quotient equivalence retains its original ambient representative.**
For original x:M, the actual familyIsoSimultaneousKernelQuotient maps [x]
to [c x]. This is the native quotient equivalence characteristic, preserving
the original operator indices and coefficient carrier rather than a proxy model.

Source: derived here.
-/
@[simp]
theorem familyIsoSimultaneousKernelQuotient_mk
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (c : M ≃ₗ[R] N) (h : ∀ k, c.toLinearMap.comp (a (r k)) = (b k).comp c.toLinearMap)
    (hr : Function.Surjective r) (x : M) :
    familyIsoSimultaneousKernelQuotient a b r c h hr (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (c x) := rfl

/-- **The actual inverse family quotient equivalence recovers the original representative.**
For original y:N, the inverse map sends [y] to [c⁻¹y]. The native quotient
inverse and actual ambient c inverse preserve the original common-kernel relation,
so the inverse formula needs no independent inverse-selector hypothesis.

Source: derived here.
-/
@[simp]
theorem familyIsoSimultaneousKernelQuotient_symm_mk
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (c : M ≃ₗ[R] N) (h : ∀ k, c.toLinearMap.comp (a (r k)) = (b k).comp c.toLinearMap)
    (hr : Function.Surjective r) (y : N) :
    (familyIsoSimultaneousKernelQuotient a b r c h hr).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (c.symm y) := by
  apply (familyIsoSimultaneousKernelQuotient a b r c h hr).injective
  simp only [LinearEquiv.apply_symm_apply, familyIsoSimultaneousKernelQuotient_mk,
    LinearEquiv.apply_symm_apply]

/-- **The earned family quotient equivalence equals the existing native mapQ along c.**
For actual a,b,r,c,h,hr, both native maps send every original [x] to [c x].
Quotient extensionality proves equality of their linear maps, so users can
apply structural isomorphism laws to native mapQ without a second factory.

Source: derived here.
-/
theorem familyIsoSimultaneousKernelQuotient_toLinearMap
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (c : M ≃ₗ[R] N) (h : ∀ k, c.toLinearMap.comp (a (r k)) = (b k).comp c.toLinearMap)
    (hr : Function.Surjective r) :
    (familyIsoSimultaneousKernelQuotient a b r c h hr).toLinearMap =
      Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) c.toLinearMap
        (familyIntertwiner_kernel_containment a b r c.toLinearMap h) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective q
  rfl

/-- **The actual family quotient isomorphism reflects original zero classes.**
For actual a,b,r,c,h,hr and q:M/⋂ker a, its image is zero iff q is zero.
The result uses the earned native isomorphism, not a faithful-exact coefficient
functor assumption or expected kernel decomposition.

Source: derived here.
-/
theorem familyIsoSimultaneousKernelQuotient_eq_zero_iff
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (c : M ≃ₗ[R] N) (h : ∀ k, c.toLinearMap.comp (a (r k)) = (b k).comp c.toLinearMap)
    (hr : Function.Surjective r) (q : M ⧸ (⨅ j, (a j).ker)) :
    familyIsoSimultaneousKernelQuotient a b r c h hr q = 0 ↔ q = 0 :=
  (familyIsoSimultaneousKernelQuotient a b r c h hr).map_eq_zero_iff

end MathlibExt.RelationKernelLattice
