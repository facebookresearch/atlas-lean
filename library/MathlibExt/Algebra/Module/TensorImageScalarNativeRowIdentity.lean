/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageScalarObservedIdentity
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarNativeCoefficientMaps

/-!
# Identity of the actual native scalar coefficient row map

Fix an original source i:M→N, exact coefficient pair f,g with g
surjective, and scalar r annihilating C₂. The original scalar readout
gives the native common-carrier row \(\mathcal S\). Identity coefficients
give identity on its residual kernel, original connecting cokernel and
scalar image. Canonical ULift transport therefore gives the actual
short-complex identity \(\tau_{\mathrm{id}}=\mathrm{id}_{\mathcal S}\).

All ring/module worlds, the original connecting height and the extra
common lift height are retained. No faithful reader, expected diagram
or isomorphic source-model choice is supplied.

Source: actual coefficient-component identities, native short-complex
component extensionality and canonical ULift readers.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageScalarNativeRowIdentity

open CategoryTheory
open MathlibExt.TensorCoefficientImageScalarNativeShortExact
open MathlibExt.TensorCoefficientImageScalarNativeCoefficientMaps
open MathlibExt.TensorImageConnectingCokernelIdentityComposition
open MathlibExt.TensorImageScalarObservedIdentity

universe uR uM uN u0 u1 u2 uH uJ

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]

/-- Actual identity coefficients give the identity native short-complex
map \(\tau_{\mathrm{id}}=\mathrm{id}_{\mathcal S}\). The common carrier still contains
every independent world and the arbitrary extra height uJ.

Source: the three earned component identities and native component extensionality. -/
theorem tensorImageScalarNativeCoefficientMap_id
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) :
    tensorImageScalarNativeCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      u0, u1, u2, uH, uJ} f g hfg hg f g hfg hg
        LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) i r hr hr =
      𝟙 (tensorImageConnectingScalarNativeShortComplex.{uR, uM, uN, u0, u1, u2, uH,
        max uJ (max uH (max u0 (max u1 u2)))} f g hfg hg i r hr) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        u0, u1, u2, uH} f g hfg hg f g hfg hg
          LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) i r hr hr x.down = x.down
    rw [tensorImageScalarResidualKernelCoefficientMap_id, LinearMap.id_apply]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        u0, u1, u2, uH} f g hfg hg f g hfg hg
          LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) i x.down = x.down
    rw [tensorImageConnectingCokernelCoefficientMap_id, LinearMap.id_apply]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change tensorImageScalarRangeCoefficientMap f f LinearMap.id LinearMap.id
        (by simp) i r x.down = x.down
    rw [tensorImageScalarRangeCoefficientMap_id, LinearMap.id_apply]

end MathlibExt.TensorImageScalarNativeRowIdentity
