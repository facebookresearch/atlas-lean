/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorSourceKernelCoefficientMaps
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Actual coefficient isomorphisms transport native tensor kernels

Fix a commutative ring R and an actual source map i:M→N. A specified coefficient
isomorphism e:C≃D gives an earned linear equivalence between ker(i⊗id_C) and
ker(i⊗id_D). Its maps are the actual coefficient kernel maps of e and e.symm;
identity, ordered composition, and original coefficient squares are retained.

No injectivity of i, flatness, faithful reader, or expected kernel comparison
is assumed. All source and coefficient carrier universes remain independent.
The native inverse-map constructor is reused with the already-earned map laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uC uD uE uF

namespace MathlibExt.TensorSourceKernelCoefficients

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C : Type uC} [AddCommGroup C] [Module R C]
variable {D : Type uD} [AddCommGroup D] [Module R D]
variable {E : Type uE} [AddCommGroup E] [Module R E]
variable {F : Type uF} [AddCommGroup F] [Module R F]

/-- For an actual source map i:M→N and specified coefficient e:C≃ₗD, the native
kernel coefficient maps of e and e.symm are mutual inverses. The resulting
kernel equivalence is earned from actual inverse coefficient equations.

Source: coefficient identity/composition laws and native `LinearEquiv.ofLinearMap`. -/
def sourceTensorKernelCoefficientEquiv (i : M →ₗ[R] N) (e : C ≃ₗ[R] D) :
    (i.rTensor C).ker ≃ₗ[R] (i.rTensor D).ker :=
  LinearEquiv.ofLinearMap
    (sourceTensorKernelCoefficientMap i e.toLinearMap)
    (sourceTensorKernelCoefficientMap i e.symm.toLinearMap)
    (by
      have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro x
        exact e.apply_symm_apply x
      rw [← sourceTensorKernelCoefficientMap_comp, he, sourceTensorKernelCoefficientMap_id])
    (by
      have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro x
        exact e.symm_apply_apply x
      rw [← sourceTensorKernelCoefficientMap_comp, he, sourceTensorKernelCoefficientMap_id])

/-- The forward kernel equivalence is exactly the original coefficient map of
its specified e, without a change of tensor representatives.

Source: the native inverse-map constructor's forward linear map. -/
theorem sourceTensorKernelCoefficientEquiv_toLinearMap (i : M →ₗ[R] N) (e : C ≃ₗ[R] D) :
    (sourceTensorKernelCoefficientEquiv i e).toLinearMap =
      sourceTensorKernelCoefficientMap i e.toLinearMap := rfl

/-- The actual inverse kernel equivalence is the original map of e.symm.
Source: the native inverse-map constructor's inverse linear map. -/
theorem sourceTensorKernelCoefficientEquiv_symm_toLinearMap
    (i : M →ₗ[R] N) (e : C ≃ₗ[R] D) :
    (sourceTensorKernelCoefficientEquiv i e).symm.toLinearMap =
      sourceTensorKernelCoefficientMap i e.symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  rfl

/-- For an original x∈ker(i⊗id_C), the forward equivalence has underlying tensor
value e_M(x), retaining the actual source element and specified coefficient.

Source: the original kernel coefficient value formula. -/
theorem sourceTensorKernelCoefficientEquiv_value (i : M →ₗ[R] N) (e : C ≃ₗ[R] D)
    (x : (i.rTensor C).ker) :
    (sourceTensorKernelCoefficientEquiv i e x).val = (e.toLinearMap.lTensor M) x.val := rfl

/-- For y∈ker(i⊗id_D), the inverse retains the literal tensor value e.symm_M(y).
Source: the actual inverse kernel coefficient map. -/
theorem sourceTensorKernelCoefficientEquiv_inverse_value (i : M →ₗ[R] N) (e : C ≃ₗ[R] D)
    (y : (i.rTensor D).ker) :
    ((sourceTensorKernelCoefficientEquiv i e).symm y).val =
      (e.symm.toLinearMap.lTensor M) y.val := rfl

/-- The specified coefficient identity transports the actual kernel by identity.
Source: the original coefficient kernel identity law. -/
theorem sourceTensorKernelCoefficientEquiv_refl (i : M →ₗ[R] N) :
    (sourceTensorKernelCoefficientEquiv i (LinearEquiv.refl R C)).toLinearMap = LinearMap.id :=
  sourceTensorKernelCoefficientMap_id i

/-- Original coefficient isomorphisms e:C≃D and e':D≃E retain their ordered
composition on native tensor kernels, j_(e'∘e)=j_e'∘j_e, in independent worlds.

Source: the actual coefficient kernel composition law. -/
theorem sourceTensorKernelCoefficientEquiv_trans (i : M →ₗ[R] N)
    (e : C ≃ₗ[R] D) (e' : D ≃ₗ[R] E) :
    (sourceTensorKernelCoefficientEquiv i (e.trans e')).toLinearMap =
      (sourceTensorKernelCoefficientEquiv i e').toLinearMap.comp
        (sourceTensorKernelCoefficientEquiv i e).toLinearMap := by
  change sourceTensorKernelCoefficientMap i (e'.toLinearMap.comp e.toLinearMap) =
    (sourceTensorKernelCoefficientMap i e'.toLinearMap).comp
      (sourceTensorKernelCoefficientMap i e.toLinearMap)
  exact sourceTensorKernelCoefficientMap_comp i e.toLinearMap e'.toLinearMap

/-- Fix original coefficient maps f:C→E, g:D→F and specified isomorphisms
 e:C≃D, e':E≃F with the original input square g∘e=e'∘f. The earned tensor-kernel
square commutes with those actual maps and isomorphisms, without a kernel-square premise.

Source: the original coefficient equation and kernel coefficient composition laws. -/
theorem sourceTensorKernelCoefficientEquiv_naturality (i : M →ₗ[R] N)
    (e : C ≃ₗ[R] D) (e' : E ≃ₗ[R] F) (f : C →ₗ[R] E) (g : D →ₗ[R] F)
    (h : g.comp e.toLinearMap = e'.toLinearMap.comp f) :
    (sourceTensorKernelCoefficientMap i g).comp
        (sourceTensorKernelCoefficientEquiv i e).toLinearMap =
      (sourceTensorKernelCoefficientEquiv i e').toLinearMap.comp
        (sourceTensorKernelCoefficientMap i f) := by
  change (sourceTensorKernelCoefficientMap i g).comp
      (sourceTensorKernelCoefficientMap i e.toLinearMap) =
    (sourceTensorKernelCoefficientMap i e'.toLinearMap).comp
      (sourceTensorKernelCoefficientMap i f)
  rw [← sourceTensorKernelCoefficientMap_comp, ← sourceTensorKernelCoefficientMap_comp, h]

end MathlibExt.TensorSourceKernelCoefficients
