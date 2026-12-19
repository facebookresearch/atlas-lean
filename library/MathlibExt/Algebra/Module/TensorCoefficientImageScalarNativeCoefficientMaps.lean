/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarNativeShortExact
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarObservedNaturality

/-!
# Actual coefficient maps of native scalar short exact rows

Fix an original source i:M→N and two exact coefficient pairs f,g and f',g'
with their last maps surjective. Original a₀,a₁,a₂ satisfy both coefficient
squares, and r annihilates both last modules. The independent coefficient
worlds and connecting heights are retained. A further height puts both
native short exact rows in the same common carrier universe.

The left component is the earned residual-kernel map, the middle component
is the original further-cokernel map, and the right component is the actual
scalar-image map. Native ULift module equivalences transport these three
maps into ModuleCat. Their two squares follow from the original readout
naturality, rather than an expected diagram or a faithful-reader premise.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).
Coefficient notation: \(\phi:T\to T'\), \(\bar\phi:A\to A'\) are the original target maps;
\(\phi_{\ker},\phi_{\rm obs},\phi_{\rm im}\) are their earned restrictions and quotients.
\(\mathcal S\) denotes the actual native common-carrier scalar row.

Source: the actual residual and scalar-image coefficient maps, native
ShortComplex.homMk and canonical ULift module equivalences.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageScalarNativeCoefficientMaps

open CategoryTheory
open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExt.TensorCoefficientImageScalarReadoutNaturality
open MathlibExt.TensorCoefficientImageScalarObservedNaturality
open MathlibExt.TensorCoefficientImageScalarNativeShortExact

universe uR uM uN u0 u1 u2 uH v0 v1 v2 vH uJ

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable {D₀ : Type v0} {D₁ : Type v1} {D₂ : Type v2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁]
variable [AddCommGroup D₂] [Module R D₂]
variable (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
variable (hfg : Function.Exact f g) (hg : Function.Surjective g)
variable (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
variable (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
variable (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
variable (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁) (i : M →ₗ[R] N)
variable (r : R) (hr : ∀ c : C₂, r • c = 0) (hr' : ∀ d : D₂, r • d = 0)

/-- The original coefficient squares earn a morphism between the two
actual native scalar short exact rows. Its common carrier contains all
source/target worlds, both original connecting heights and arbitrary uJ.
The three components are canonical transports of actual original maps.

\(\tau:\mathcal S\to\mathcal S'\), with original components \(\phi_{\ker},\bar\phi,\phi_{\rm im}\).

Source: earned scalar-readout naturality and native ShortComplex.homMk. -/
def tensorImageScalarNativeCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
    v0, v1, v2, vH, uJ} :
    tensorImageConnectingScalarNativeShortComplex.{uR, uM, uN, u0, u1, u2, uH,
      max uJ (max vH (max v0 (max v1 v2)))} f g hfg hg i r hr ⟶
    tensorImageConnectingScalarNativeShortComplex.{uR, uM, uN, v0, v1, v2, vH,
      max uJ (max uH (max u0 (max u1 u2)))} f' g' hfg' hg' i r hr' := by
  refine ShortComplex.homMk
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.comp
      ((tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr').comp
          ULift.moduleEquiv.toLinearMap)))
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.comp
      ((tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i).comp
          ULift.moduleEquiv.toLinearMap)))
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.comp
      ((tensorImageScalarRangeCoefficientMap f f' a₀ a₁ hf i r).comp
        ULift.moduleEquiv.toLinearMap))) ?_ ?_
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    apply Subtype.ext
    change tensorImageConnectingScalarReadout.{uR, uM, uN, v0, v1, v2, vH}
        f' g' hfg' hg' i r hr'
          (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
            v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i x.down) =
      tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i
        (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i r hr x.down)
    have hs := tensorImageConnectingScalarReadout_coefficient_naturality
      f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr'
    exact (LinearMap.congr_fun hs x.down).symm

/-- The middle native component reads down to the actual further
coefficient cokernel value. The common carrier transport preserves the
original quotient rather than replacing its representative.

\(\operatorname{down}(\tau_2(\operatorname{up}z))=\bar\phi(z)\).

Source: canonical ULift transport of the actual middle coefficient map. -/
theorem tensorImageScalarNativeCoefficientMap_middle_value
    (z : ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range) :
    ((tensorImageScalarNativeCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      v0, v1, v2, vH, uJ} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr').τ₂.hom
        (ULift.up z)).down =
      tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i z := by
  rfl

/-- The left native component reads down to the earned residual-kernel
coefficient map. Its value remains the original further coefficient map
restricted by the proved scalar-readout square.

\(\operatorname{down}(\tau_1(\operatorname{up}x))=\phi_{\ker}(x)\).

Source: canonical ULift transport of the actual residual-kernel map. -/
theorem tensorImageScalarNativeCoefficientMap_first_value
    (x : (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr).ker) :
    ((tensorImageScalarNativeCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      v0, v1, v2, vH, uJ} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr').τ₁.hom
        (ULift.up x)).down =
      tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr' x := by
  rfl

end MathlibExt.TensorCoefficientImageScalarNativeCoefficientMaps
