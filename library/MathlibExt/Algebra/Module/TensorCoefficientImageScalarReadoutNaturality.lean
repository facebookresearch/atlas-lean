/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarObstructions
public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingNaturality

/-!
# Actual coefficient maps on scalar boundary cokernel readouts

Fix an arbitrary commutative ring R, original source i:M→N, and two original
exact coefficient pairs with surjective last maps. Original coefficient maps
a₀,a₁,a₂ satisfy the two input squares. The proved original connecting square
earns containment of the image of D in the image of D'. Native quotient
mapping then acts on the further boundary cokernels.

For a scalar r killing both last coefficient modules, the actual quotient
map commutes with the scalar readouts. Source and target coefficient worlds
and the two common lift heights are independent. A surjective last coefficient
map can earn target annihilation from source annihilation.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).
Coefficient notation: \(\phi:T\to T'\), \(\bar\phi:A\to A'\) are the original target maps;
\(\phi_{\ker},\phi_{\rm obs},\phi_{\rm im}\) are their earned restrictions and quotients.

Source: original coefficient connecting naturality, native Submodule.mapQ,
quotient surjectivity, and actual linear-map scalar equations.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageScalarReadoutNaturality

open MathlibExt.TensorSourceKernelCoefficients
open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions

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

/-- For an actual surjective last coefficient map a₂:C₂→D₂, a scalar r killing
C₂ also kills D₂. This earns the target witness used by the scalar readout,
without a separate target-annihilation or comparison-isomorphism premise.

\(a_2\text{ surjective},\ rC_2=0\Longrightarrow rD_2=0\).

Source: actual surjectivity and the original coefficient linear-map scalar law. -/
theorem coefficient_scalar_annihilator_of_surjective (a₂ : C₂ →ₗ[R] D₂)
    (ha₂ : Function.Surjective a₂) (r : R) (hr : ∀ c : C₂, r • c = 0) :
    ∀ d : D₂, r • d = 0 := by
  intro d
  obtain ⟨c, rfl⟩ := ha₂ d
  rw [← map_smul, hr, map_zero]

/-- The original input squares a₁f=f'a₀ and a₂g=g'a₁ earn a map of the actual
further connecting cokernels T/range(D)→T'/range(D'). Both exact pairs and
their last surjectivity witnesses are explicit; no connecting-square premise
or desired quotient comparison is supplied.

\(\bar\phi:A\to A',\quad\bar\phi(q_Dy)=q_{D'}\phi(y)\).

Source: proved original coefficient naturality and native quotient mapping. -/
def tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
    v0, v1, v2, vH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁) (i : M →ₗ[R] N) :
    (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range) →ₗ[R]
    (((f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, v0, v1, v2, vH} f' g' hfg' hg' i).range) :=
  (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mapQ
    (tensorImageOriginalConnecting.{uR, uM, uN, v0, v1, v2, vH} f' g' hfg' hg' i).range
    (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i) (by
      rintro y ⟨x, rfl⟩
      refine ⟨sourceTensorKernelCoefficientMap i a₂ x, ?_⟩
      have hs : (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i).comp
          (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) =
        (tensorImageOriginalConnecting.{uR, uM, uN, v0, v1, v2, vH} f' g' hfg' hg' i).comp
          (sourceTensorKernelCoefficientMap i a₂) :=
        tensorImageOriginalConnecting_coefficient_naturality
          f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i
      have hv := congrArg
        (fun h : (i.rTensor C₂).ker →ₗ[R]
          ((f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range) => h x) hs
      exact hv.symm)

/-- On an original target representative y∈T, the earned further quotient map
retains the actual coefficient cokernel value: [y]↦[φ(y)]. The two quotient
objects and independent common lift heights remain specified.

\(\bar\phi(q_Dy)=q_{D'}\phi(y)\).

Source: native quotient-map evaluation at the actual original representative. -/
theorem tensorImageConnectingCokernelCoefficientMap_mkQ
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁) (i : M →ₗ[R] N)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :
    tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
      v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i
        ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range.mkQ y) =
      (tensorImageOriginalConnecting.{uR, uM, uN, v0, v1, v2, vH}
        f' g' hfg' hg' i).range.mkQ (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i y) := rfl

/-- For the original input coefficient squares and scalar witnesses on C₂,D₂,
the actual further quotient map commutes with scalar readouts:
φ∘readout_r=readout'_r∘cokerMap. Kernel containment is earned from the original
connecting square, and all coefficient worlds and lift heights are independent.

\(\phi\circ\ell=\ell'\circ\bar\phi\).

Source: quotient surjectivity, actual quotient-map/readout values, and φ's linearity. -/
theorem tensorImageConnectingScalarReadout_coefficient_naturality
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[R] D₁) (g' : D₁ →ₗ[R] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (a₂ : C₂ →ₗ[R] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) (hr' : ∀ d : D₂, r • d = 0) :
    (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i).comp
      (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr) =
    (tensorImageConnectingScalarReadout.{uR, uM, uN, v0, v1, v2, vH}
      f' g' hfg' hg' i r hr').comp
      (tensorImageConnectingCokernelCoefficientMap.{uR, uM, uN, u0, u1, u2, uH,
        v0, v1, v2, vH} f g hfg hg f' g' hfg' hg' a₀ a₁ a₂ hf hgt i) := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective z
  simp only [LinearMap.comp_apply, tensorImageConnectingCokernelCoefficientMap_mkQ,
    tensorImageConnectingScalarReadout_mkQ]
  exact map_smul (tensorImageCoefficientCokernelMap f f' a₀ a₁ hf i) r y

end MathlibExt.TensorCoefficientImageScalarReadoutNaturality
