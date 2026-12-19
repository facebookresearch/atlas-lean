/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageConnectingCokernelIdentityComposition
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarObservedNaturality

/-!
# Actual identity maps on residual scalar kernels and observed quotients

Fix an original exact coefficient pair f,g with g surjective, an original
source i:M→N and scalar r annihilating C₂. Write D for the original
connecting map, A for its actual cokernel, and ℓ:A→T for the scalar readout.
All coefficient worlds and the original connecting height remain independent.

Identity coefficients give identity on the actual residual kernel ker(ℓ)
and on its observed quotient A/ker(ℓ). The restrictions and quotient
containments were earned from the original readout square; the identity
laws now retain the same original classes. No expected isomorphism,
faithful reader or desired diagram is assumed.

Source: actual further-cokernel identity, residual-kernel values and
native quotient-map evaluation.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageScalarObservedIdentity

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExt.TensorCoefficientImageScalarReadoutNaturality
open MathlibExt.TensorCoefficientImageScalarObservedNaturality
open MathlibExt.TensorImageConnectingCokernelIdentityComposition
open MathlibExt.TensorImageCoefficientIdentityComposition

universe uR uM uN u0 u1 u2 uH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]

/-- Identity coefficients give identity on the actual residual scalar
kernel: \(\phi_{\ker,1}=\mathrm{id}_{\ker\ell}\). The same original
connecting height, scalar witness and cokernel classes remain fixed.

Source: actual further-cokernel identity and native residual restrictions. -/
theorem tensorImageScalarResidualKernelCoefficientMap_id
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) :
    tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      u0, u1, u2, uH} f g hfg hg f g hfg hg
        LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) i r hr hr =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      u0, u1, u2, uH} f g hfg hg f g hfg hg
        LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) i x.val = x.val
  rw [tensorImageConnectingCokernelCoefficientMap_id, LinearMap.id_apply]

/-- Identity coefficients also give identity on the actual observed
quotient: \(\phi_{\rm obs,1}=\mathrm{id}_{A/\ker\ell}\). Its native
projection and original scalar readout are unchanged.

Source: actual observed quotient values and the further-cokernel identity. -/
theorem tensorImageScalarObservedCoefficientMap_id
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) :
    tensorImageScalarObservedCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      u0, u1, u2, uH} f g hfg hg f g hfg hg
        LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) i r hr hr =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i r hr).ker.mkQ_surjective x
  simp only [tensorImageScalarObservedCoefficientMap_mkQ,
    tensorImageConnectingCokernelCoefficientMap_id, LinearMap.id_apply]

/-- Identity coefficients give identity on the actual scalar image:
\(\phi_{\rm im,1}=\mathrm{id}_{\operatorname{range}(r\,\mathrm{id}_T)}\).
Only the original first coefficient square is needed for this component.

Source: original image-quotient identity and native scalar-image restrictions. -/
theorem tensorImageScalarRangeCoefficientMap_id
    (f : C₀ →ₗ[R] C₁) (i : M →ₗ[R] N) (r : R) :
    tensorImageScalarRangeCoefficientMap f f LinearMap.id LinearMap.id (by simp) i r =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change tensorImageCoefficientCokernelMap f f LinearMap.id LinearMap.id (by simp) i x.val =
    x.val
  rw [tensorImageCoefficientCokernelMap_id, LinearMap.id_apply]

end MathlibExt.TensorImageScalarObservedIdentity
