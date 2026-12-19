/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarKernelCharts
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarReadoutNaturality

/-!
# Coefficient naturality of residual scalar kernels and observed quotients

Fix an arbitrary commutative ring R, an original source i:M→N, and two
exact coefficient pairs f,g and f',g', with their last maps surjective.
Original coefficient maps a₀,a₁,a₂ satisfy a₁f=f'a₀ and a₂g=g'a₁.
All coefficient worlds and both common lift heights are independent.

For a scalar r annihilating both last modules, the actual coefficient
square gives a map between residual kernels of the scalar readouts, and
then a map between their observed quotient objects. On the scalar images
the map is the restriction of the original target-coefficient map. The
earned first-isomorphism charts commute with these three actual maps.
No kernel-containment, comparison isomorphism or faithful-reader outcome
is supplied as a hypothesis.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).
Coefficient notation: \(\phi:T\to T'\), \(\bar\phi:A\to A'\) are the original target maps;
\(\phi_{\ker},\phi_{\rm obs},\phi_{\rm im}\) are their earned restrictions and quotients.
\(q_{\ker\ell}\) is the residual-kernel projection and \(\chi\) the earned observed chart.

Source: original connecting coefficient naturality, the earned further
quotient map and scalar readout square, native Submodule.mapQ and the
actual quotient-kernel charts.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageScalarObservedNaturality

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExt.TensorCoefficientImageScalarKernelCharts
open MathlibExt.TensorCoefficientImageScalarReadoutNaturality

universe uR uM uN u0 u1 u2 uH v0 v1 v2 vH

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

/-- Original input coefficient squares give a map ker(ℓ)→ker(ℓ') between
the actual residual scalar kernels. Its value is the original further
coefficient quotient map. Kernel containment is earned from the proved
scalar-readout square, with both coefficient worlds and heights retained.

\(\phi_{\ker}:\ker\ell\to\ker\ell',\quad\phi_{\ker}(x)=\bar\phi(x)\).

Source: original scalar-readout naturality and native restrictions. -/
def tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
    v0, v1, v2, vH} :
    (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr).ker →ₗ[R]
    (tensorImageConnectingScalarReadout.{uR, uM, uN, v0, v1, v2, vH}
      f' g' hfg' hg' i r hr').ker :=
  ((tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i).domRestrict
      (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr).ker).codRestrict
    (tensorImageConnectingScalarReadout.{uR, uM, uN, v0, v1, v2, vH}
      f' g' hfg' hg' i r hr').ker (by
        intro x
        have hs := tensorImageConnectingScalarReadout_coefficient_naturality
          f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr'
        have hv := congrArg (fun h :
            (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
              (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
                f g hfg hg i).range) →ₗ[R]
              ((f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range) => h x.val) hs
        exact hv.symm.trans (by
          rw [LinearMap.comp_apply, x.property, map_zero]))

/-- The same actual coefficient data gives an observed quotient map
(T/range(D))/ker(ℓ)→(T'/range(D'))/ker(ℓ'). Its defining containment is the
earned residual-kernel map, not an independent outcome premise.

\(\phi_{\rm obs}:A/\ker\ell\to A'/\ker\ell'\).

Source: native Submodule.mapQ applied to the actual further coefficient map. -/
def tensorImageScalarObservedCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
    v0, v1, v2, vH} :
    ((((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range) ⧸
      (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr).ker) →ₗ[R]
    ((((f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, v0, v1, v2, vH}
        f' g' hfg' hg' i).range) ⧸
      (tensorImageConnectingScalarReadout.{uR, uM, uN, v0, v1, v2, vH}
        f' g' hfg' hg' i r hr').ker) :=
  (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i r hr).ker.mapQ
    (tensorImageConnectingScalarReadout.{uR, uM, uN, v0, v1, v2, vH}
      f' g' hfg' hg' i r hr').ker
    (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i) (by
        intro x hx
        exact (tensorImageScalarResidualKernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
          v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr'
            ⟨x, hx⟩).property)

/-- The original target-coefficient map restricts to scalar images
range(r•id_T)→range(r•id_T'). It sends r•y to r•φ(y); only the original
first coefficient square is required for this map.

\(\phi_{\rm im}:\operatorname{range}(r\,\mathrm{id}_T)\to\operatorname{range}(r\,\mathrm{id}_{T'})\).

Source: native domain/codomain restrictions and actual coefficient linearity. -/
def tensorImageScalarRangeCoefficientMap :
    (r • (LinearMap.id :
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))).range →ₗ[R]
    (r • (LinearMap.id :
      ((f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range) →ₗ[R]
      ((f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range))).range :=
  ((tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i).domRestrict
    (r • (LinearMap.id :
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))).range).codRestrict
    (r • (LinearMap.id :
      ((f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range) →ₗ[R]
      ((f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range))).range (by
        intro x
        obtain ⟨y, hy⟩ := x.property
        refine ⟨tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i y, ?_⟩
        change r • tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i y =
          tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i x.val
        rw [← map_smul]
        exact congrArg (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i) hy)

/-- At an actual further boundary-cokernel representative z, the observed
coefficient map gives [z]↦[cokerMap(z)] in the specified residual-kernel
quotient. Both independent lift heights remain explicit.

\(\phi_{\rm obs}(q_{\ker\ell}z)=q_{\ker\ell'}\bar\phi(z)\).

Source: native quotient-map evaluation at the actual representative. -/
theorem tensorImageScalarObservedCoefficientMap_mkQ
    (z : ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range) :
    tensorImageScalarObservedCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr'
        ((tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i r hr).ker.mkQ z) =
      (tensorImageConnectingScalarReadout.{uR, uM, uN, v0, v1, v2, vH}
        f' g' hfg' hg' i r hr').ker.mkQ
          (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
            v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i z) := rfl

/-- The two earned observed-quotient charts commute with the actual
coefficient maps: chart'∘observedMap=scalarRangeMap∘chart. On original
representatives this is exactly φ(r•y)=r•φ(y), after both specified
quotient projections. No chart or naturality conclusion is assumed.

\(\chi'\circ\phi_{\rm obs}=\phi_{\rm im}\circ\chi\).

Source: two native quotient surjections, actual quotient values and linearity. -/
theorem tensorImageConnectingScalarQuotKernelEquiv_coefficient_naturality :
    (tensorImageConnectingScalarQuotKernelEquiv.{uR, uM, uN, v0, v1, v2, vH}
      f' g' hfg' hg' i r hr').toLinearMap.comp
      (tensorImageScalarObservedCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i r hr hr') =
    (tensorImageScalarRangeCoefficientMap f f' a₀ a₁ hf i r).comp
      (tensorImageConnectingScalarQuotKernelEquiv.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr).toLinearMap := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i r hr).ker.mkQ_surjective z
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    tensorImageScalarObservedCoefficientMap_mkQ,
    tensorImageConnectingCokernelCoefficientMap_mkQ,
    tensorImageConnectingScalarQuotKernelEquiv_value]
  change r • tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i y =
    tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i (r • y)
  exact (map_smul (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i) r y).symm

end MathlibExt.TensorCoefficientImageScalarObservedNaturality
