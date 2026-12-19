/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalConnecting
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarObstructions

/-!
# Actual scalar readout squares under semilinear ring transport

Let σ:R→S be an arbitrary homomorphism of commutative rings. Keep the
original source and coefficient squares, exact coefficient pairs with
surjective last maps, and independent source/target connecting heights.
The actual original connecting square earns a further semilinear map
\(A_R=T_R/\operatorname{range}D_R\to_\sigma
A_S=T_S/\operatorname{range}D_S\).

For actual scalar witnesses rC₂=0 and σ(r)D₂=0, the original readouts
satisfy \(\Psi_T\ell_r=\ell'_{\sigma(r)}\Psi_A\). Surjectivity of the
actual last coefficient map earns the target scalar witness when needed.
Neither ring-map surjectivity, scalar regularity transport, tensor
faithfulness nor an expected quotient isomorphism is assumed.

Source: the earned original semilinear connecting square, native quotient
mapping and literal semilinear scalar equations.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageSemilinearScalarReadouts

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearOriginalConnecting

universe uR uS uM uN vM vN u0 u1 u2 uH v0 v1 v2 vH

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable {M : Type uM} {N : Type uN} {M' : Type vM} {N' : Type vN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable {D₀ : Type v0} {D₁ : Type v1} {D₂ : Type v2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable [AddCommGroup D₀] [Module S D₀] [AddCommGroup D₁] [Module S D₁]
variable [AddCommGroup D₂] [Module S D₂]

/-- The actual original semilinear connecting square earns the further
quotient map \(\Psi_A:A_R\to_\sigma A_S\). Its range containment is
proved from that square, retaining both original connecting quotients.

Source: actual semilinear connecting naturality and native Submodule.mapQ. -/
def tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
    u0, u1, u2, uH, v0, v1, v2, vH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[S] D₁) (g' : D₁ →ₗ[S] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁) (a₂ : C₂ →ₛₗ[σ] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁)
    (hi : βN.comp i = i'.comp βM) :
    (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range) →ₛₗ[σ]
    (((f'.lTensor N').range ⧸ (tensorImageSourceMap f' i').range) ⧸
      (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').range) :=
  (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mapQ
    (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').range
    (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi) (by
      rintro y ⟨x, rfl⟩
      refine ⟨tensorImageSemilinearKernelMap σ i i' βM βN a₂ hi x, ?_⟩
      have hs := tensorImageSemilinearOriginalConnecting_naturality σ
        f g hfg hg f' g' hfg' hg' i i' βM βN a₀ a₁ a₂ hf hgt hi
      exact (LinearMap.congr_fun hs x).symm)

/-- At an actual original target y∈T_R, the further semilinear quotient
map retains \(\Psi_A(q_{D_R}y)=q_{D_S}\Psi_T(y)\). No target
comparison isomorphism or selected replacement is supplied.

Source: native semilinear quotient-map evaluation at the original representative. -/
theorem tensorImageSemilinearConnectingCokernelMap_mkQ
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[S] D₁) (g' : D₁ →ₗ[S] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁) (a₂ : C₂ →ₛₗ[σ] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁)
    (hi : βN.comp i = i'.comp βM)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :
    tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
      u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
        i i' βM βN a₀ a₁ a₂ hf hgt hi
          ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ y) =
      (tensorImageOriginalConnecting.{uS, vM, vN, v0, v1, v2, vH} f' g' hfg' hg' i').range.mkQ
        (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi y) := rfl

/-- A surjective actual σ-semilinear coefficient map a₂:C₂→D₂ transports
an original scalar annihilator to \(\sigma(r)D_2=0\). This uses that
actual coefficient map, with no ring-map-surjectivity or regularity premise.

Source: semilinear scalar compatibility and actual coefficient surjectivity. -/
theorem semilinear_coefficient_annihilator_of_surjective
    (a₂ : C₂ →ₛₗ[σ] D₂) (ha₂ : Function.Surjective a₂)
    (r : R) (hr : ∀ c : C₂, r • c = 0) : ∀ d : D₂, σ r • d = 0 := by
  intro d
  obtain ⟨c, rfl⟩ := ha₂ d
  have hs := a₂.map_smulₛₗ r c
  exact hs.symm.trans (by rw [hr, map_zero])

/-- The actual original scalar readouts satisfy
\(\Psi_T\ell_r=\ell'_{\sigma(r)}\Psi_A\) under the original
semilinear source/coefficient squares and the two actual scalar witnesses.
The target witness may be earned by the preceding surjectivity criterion.

Source: original quotient representatives and actual semilinear scalar compatibility. -/
theorem tensorImageSemilinearConnectingScalarReadout_naturality
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : D₀ →ₗ[S] D₁) (g' : D₁ →ₗ[S] D₂)
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁) (a₂ : C₂ →ₛₗ[σ] D₂)
    (hf : a₁.comp f = f'.comp a₀) (hgt : a₂.comp g = g'.comp a₁)
    (hi : βN.comp i = i'.comp βM)
    (r : R) (hr : ∀ c : C₂, r • c = 0) (hr' : ∀ d : D₂, σ r • d = 0) :
    (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi).comp
      (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i r hr) =
    (tensorImageConnectingScalarReadout.{uS, vM, vN, v0, v1, v2, vH}
      f' g' hfg' hg' i' (σ r) hr').comp
      (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
        u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
          i i' βM βN a₀ a₁ a₂ hf hgt hi) := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective z
  simp only [LinearMap.comp_apply, tensorImageSemilinearConnectingCokernelMap_mkQ,
    tensorImageConnectingScalarReadout_mkQ]
  exact (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi).map_smulₛₗ r y

end MathlibExt.TensorImageSemilinearScalarReadouts
