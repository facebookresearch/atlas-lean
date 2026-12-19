/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorAnnihilatorSemilinearSourceKernels
public import MathlibExt.Algebra.Module.TensorCoefficientSemilinearAnnihilatorCoherence
public import MathlibExt.Algebra.Module.TensorImageSemilinearConnectingComposition

/-!
# Normalized ordered composition of actual annihilator source-kernel maps

Fix σ:R→S and τ:S→U, three original exact coefficient/source data sets,
and two actual semilinear coefficient transformations with surjective
last components. Original unit-preserving semilinear ring-module maps
B:R→S and B':S→U earn their native ideal-inclusion squares.

The actual annihilator tensor-kernel maps preserve ordered composition
over τ∘σ. Their composite ideal and connecting-cokernel maps are the
normalized maps earned from the composite original coefficient data.
Every ring/module world and all original connecting heights remain
independent; no expected kernel map or faithful-reader premise is supplied.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).
\(\Psi_T,\Psi_A\) are the actual original semilinear target and cokernel maps, and \(j_R:I_R\hookrightarrow R\).

Source: native tensor composition, actual coefficient-ideal and original
connecting-cokernel refinement laws.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorAnnihilatorSourceKernelComposition

open MathlibExt.TensorImageSemilinearComposition
open MathlibExt.TensorImageSemilinearConnectingComposition
open MathlibExt.TensorImageSemilinearScalarReadouts
open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
open MathlibExt.TensorCoefficientSemilinearAnnihilatorCoherence
open MathlibExt.TensorAnnihilatorSemilinearSourceKernels

universe uR uS uU uM uN vM vN wM wN u0 u1 u2 uH v0 v1 v2 vH w0 w1 w2 wH

variable {R : Type uR} {S : Type uS} {U : Type uU}
variable [CommRing R] [CommRing S] [CommRing U]
variable (σ : R →+* S) (τ : S →+* U)
variable {M : Type uM} {N : Type uN} {M' : Type vM} {N' : Type vN}
variable {M'' : Type wM} {N'' : Type wN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
variable [AddCommGroup M''] [Module U M''] [AddCommGroup N''] [Module U N'']
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable {D₀ : Type v0} {D₁ : Type v1} {D₂ : Type v2}
variable {E₀ : Type w0} {E₁ : Type w1} {E₂ : Type w2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable [AddCommGroup D₀] [Module S D₀] [AddCommGroup D₁] [Module S D₁]
variable [AddCommGroup D₂] [Module S D₂]
variable [AddCommGroup E₀] [Module U E₀] [AddCommGroup E₁] [Module U E₁]
variable [AddCommGroup E₂] [Module U E₂]
variable (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
variable (hfg : Function.Exact f g) (hg : Function.Surjective g)
variable (f' : D₀ →ₗ[S] D₁) (g' : D₁ →ₗ[S] D₂)
variable (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
variable (f'' : E₀ →ₗ[U] E₁) (g'' : E₁ →ₗ[U] E₂)
variable (hfg'' : Function.Exact f'' g'') (hg'' : Function.Surjective g'')
variable (i : M →ₗ[R] N) (i' : M' →ₗ[S] N') (i'' : M'' →ₗ[U] N'')
variable (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
variable (γM : M' →ₛₗ[τ] M'') (γN : N' →ₛₗ[τ] N'')
variable (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁) (a₂ : C₂ →ₛₗ[σ] D₂)
variable (b₀ : D₀ →ₛₗ[τ] E₀) (b₁ : D₁ →ₛₗ[τ] E₁) (b₂ : D₂ →ₛₗ[τ] E₂)
variable (ha : a₁.comp f = f'.comp a₀) (hga : a₂.comp g = g'.comp a₁)
variable (hb : b₁.comp f' = f''.comp b₀) (hgb : b₂.comp g' = g''.comp b₁)
variable (hi : βN.comp i = i'.comp βM) (hj : γN.comp i' = i''.comp γM)
variable (ha₂ : Function.Surjective a₂) (hb₂ : Function.Surjective b₂)
variable (B : R →ₛₗ[σ] S) (B' : S →ₛₗ[τ] U) (hB : B 1 = 1) (hB' : B' 1 = 1)

/-- Actual annihilator source-kernel maps satisfy the normalized ordered
composition law \(\kappa_{I,\tau}\kappa_{I,\sigma}=
\kappa_{I,\tau\circ\sigma}\). Composite coefficient and unit witnesses
are earned; every original source and connecting height is retained.

\(\kappa_{I,\tau}\kappa_{I,\sigma}=\kappa_{I,\tau\circ\sigma}\), with normalized original data.

Source: literal tensor-kernel values and actual ideal/connecting-cokernel composition. -/
theorem annihilatorSemilinearTensorKernelMap_comp :
    (annihilatorSemilinearTensorKernelMap.{uS, uU, vM, vN, wM, wN,
      v0, v1, v2, vH, w0, w1, w2, wH} τ f' g' hfg' hg' f'' g'' hfg'' hg''
        i' i'' γM γN b₀ b₁ b₂ hb hgb hj hb₂ B' hB').comp
      (annihilatorSemilinearTensorKernelMap.{uR, uS, uM, uN, vM, vN,
        u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
          i i' βM βN a₀ a₁ a₂ ha hga hi ha₂ B hB) =
    annihilatorSemilinearTensorKernelMap.{uR, uU, uM, uN, wM, wN,
      u0, u1, u2, uH, w0, w1, w2, wH} (τ.comp σ) f g hfg hg f'' g'' hfg'' hg''
        i i'' (γM.comp βM) (γN.comp βN) (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
        (tensorImageSemilinearInputSquare_comp σ τ f f' f'' a₀ a₁ b₀ b₁ ha hb)
        (tensorImageSemilinearInputSquare_comp σ τ g g' g'' a₁ a₂ b₁ b₂ hga hgb)
        (tensorImageSemilinearInputSquare_comp σ τ i i' i'' βM βN γM γN hi hj)
        (Function.Surjective.comp hb₂ ha₂) (B'.comp B)
        (by change B' (B 1) = 1; rw [hB, hB']) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, annihilatorSemilinearTensorKernelMap_value]
  rw [TensorProduct.map_map,
    coefficientSemilinearAnnihilatorMap_comp, tensorImageSemilinearConnectingCokernelMap_comp]

end MathlibExt.TensorAnnihilatorSourceKernelComposition
