/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingLifts
public import MathlibExt.Algebra.Module.TensorCoefficientImageCoefficientMaps
public import MathlibExt.Algebra.Module.TensorSourceKernelCoefficientMaps

/-!
# Original coefficient connecting naturality and carrier-choice coherence

Two actual original exact coefficient rows map by a₀,a₁,a₂ satisfying their
original coefficient squares. Their actual kernel and image-cokernel maps
commute with the earned original boundary. Each native row may use its own
common carrier height: original individual lift values prove the same raw
connecting square, with no expected boundary or chart equality assumed.

Taking the same original coefficient/source data at two heights gives the
same original raw boundary, earned from its common actual lift representative.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN u0 u1 u2 v0 v1 v2 uH vH

namespace MathlibExt.TensorCoefficientImageRows

open MathlibExt.TensorSourceKernelCoefficients

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]
variable {D₀ : Type v0} [AddCommGroup D₀] [Module R D₀]
variable {D₁ : Type v1} [AddCommGroup D₁] [Module R D₁]
variable {D₂ : Type v2} [AddCommGroup D₂] [Module R D₂]

/-- For actual original coefficient squares a₁f=f'a₀ and a₂g=g'a₁, the actual
image-cokernel map B and kernel coefficient map A give B∘D=D'∘A. Every original
lift, tensor value and quotient representative is retained; native carrier
heights and coefficient worlds may differ independently.

Source: actual individual-lift boundary values and native tensor interchange/composition. -/
theorem tensorImageOriginalConnecting_coefficient_naturality
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁) (i : M →ₗ[R] N) :
    (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i).comp
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) =
      (tensorImageOriginalConnecting.{uR, uM, uN, v0, v1, v2, vH} f' g' hfg' hg' i).comp
        (sourceTensorKernelCoefficientMap i a₂) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, z, hy, hz⟩ := tensorImageOriginalConnecting_individual_lifts f g hfg hg i x
  let x' := sourceTensorKernelCoefficientMap i a₂ x
  let y' := (a₁.lTensor M) y
  let z' := tensorImageCoefficientMap (M := N) f f' a₀ a₁ hf z
  have hcomp := congrArg (fun h : C₁ →ₗ[R] D₂ => h.lTensor M) hgt
  rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp] at hcomp
  have hv : (a₂.lTensor M) ((g.lTensor M) y) =
      (g'.lTensor M) ((a₁.lTensor M) y) :=
    congrArg (fun h : M ⊗[R] C₁ →ₗ[R] M ⊗[R] D₂ => h y) hcomp
  have hy' : (g'.lTensor M) y' = x'.val := by
    change (g'.lTensor M) ((a₁.lTensor M) y) = (a₂.lTensor M) x.val
    rw [← hv, hy]
  have hz' : z'.val = (i.rTensor D₁) y' := by
    change (a₁.lTensor N) z.val = (i.rTensor D₁) ((a₁.lTensor M) y)
    rw [hz]
    have hs := (LinearMap.lTensor_comp_rTensor M i a₁).trans
      (LinearMap.rTensor_comp_lTensor M i a₁).symm
    exact congrArg (fun h : M ⊗[R] C₁ →ₗ[R] N ⊗[R] D₁ => h y) hs
  change tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i x) =
    tensorImageOriginalConnecting.{uR, uM, uN, v0, v1, v2, vH} f' g' hfg' hg' i x'
  rw [tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i x y z hy hz, tensorImageCoefficientCokernelMap_mk]
  exact (tensorImageOriginalConnecting_eq.{uR, uM, uN, v0, v1, v2, vH}
    f' g' hfg' hg' i x' y' z' hy' hz').symm

/-- For the same original source and exact coefficient pair, two native common
carrier heights give exactly the same raw connecting linear map. This is earned
from a common actual lift representative, not a supplied choice isomorphism.

Source: original individual-lift existence and native connecting value formula. -/
theorem tensorImageOriginalConnecting_height_independent
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i =
      tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, vH} f g hfg hg i := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, z, hy, hz⟩ := tensorImageOriginalConnecting_individual_lifts f g hfg hg i x
  exact (tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i x y z hy hz).trans
      (tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, vH}
        f g hfg hg i x y z hy hz).symm

end MathlibExt.TensorCoefficientImageRows
