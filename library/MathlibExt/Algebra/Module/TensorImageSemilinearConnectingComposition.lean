/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearConnectingKernels
public import MathlibExt.Algebra.Module.TensorImageSemilinearScalarReadouts
public import MathlibExt.Algebra.Module.TensorImageSemilinearQuotientComposition

/-!
# Actual composition on original connecting kernels and cokernels

Fix σ:R→S and τ:S→U between arbitrary commutative rings. Three original
sources and exact coefficient pairs have independent worlds and
independent connecting heights. Their last coefficient maps are
surjective; two raw semilinear transformations satisfy the original
source and coefficient squares.

The actual maps on ker(D) and on T/range(D) preserve the ordered
composition τ∘σ. Composite containments were earned from the actual
connecting squares, and the laws retain the literal original classes.
No ring-map surjectivity, expected comparison or faithful tensor reader
is assumed.

Source: actual restricted kernel values, native quotient values and
the original semilinear image/kernel composition laws.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageSemilinearConnectingComposition

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearConnectingKernels
open MathlibExt.TensorImageSemilinearScalarReadouts
open MathlibExt.TensorImageSemilinearComposition
open MathlibExt.TensorImageSemilinearQuotientComposition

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

/-- Actual original connecting-kernel maps preserve ordered composition
\(\kappa_{D,\tau}\kappa_{D,\sigma}=
\kappa_{D,\tau\circ\sigma}\). Every original connecting height and
all three source/coefficient worlds remain independent.

Source: actual connecting-kernel values and native raw kernel-map composition. -/
theorem tensorImageSemilinearConnectingKernelMap_comp :
    (tensorImageSemilinearConnectingKernelMap.{uS, uU, vM, vN, wM, wN,
      v0, v1, v2, vH, w0, w1, w2, wH} τ f' g' hfg' hg' f'' g'' hfg'' hg''
        i' i'' γM γN b₀ b₁ b₂ hb hgb hj).comp
      (tensorImageSemilinearConnectingKernelMap.{uR, uS, uM, uN, vM, vN,
        u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
          i i' βM βN a₀ a₁ a₂ ha hga hi) =
    tensorImageSemilinearConnectingKernelMap.{uR, uU, uM, uN, wM, wN,
      u0, u1, u2, uH, w0, w1, w2, wH} (τ.comp σ) f g hfg hg f'' g'' hfg'' hg''
        i i'' (γM.comp βM) (γN.comp βN) (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
          (tensorImageSemilinearInputSquare_comp σ τ f f' f'' a₀ a₁ b₀ b₁ ha hb)
          (tensorImageSemilinearInputSquare_comp σ τ g g' g'' a₁ a₂ b₁ b₂ hga hgb)
          (tensorImageSemilinearInputSquare_comp σ τ i i' i'' βM βN γM γN hi hj) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, tensorImageSemilinearConnectingKernelMap_value]
  exact LinearMap.congr_fun
    (tensorImageSemilinearKernelMap_comp σ τ i i' i'' βM βN γM γN a₂ b₂ hi hj) x.val

/-- Actual original connecting-cokernel maps preserve ordered composition
\(\Psi_{A,\tau}\Psi_{A,\sigma}=\Psi_{A,\tau\circ\sigma}\).
Every quotient remains the specified original T/range(D), with both
composite coefficient squares and source square earned.

Source: actual further quotient values and original semilinear quotient-map composition. -/
theorem tensorImageSemilinearConnectingCokernelMap_comp :
    (tensorImageSemilinearConnectingCokernelMap.{uS, uU, vM, vN, wM, wN,
      v0, v1, v2, vH, w0, w1, w2, wH} τ f' g' hfg' hg' f'' g'' hfg'' hg''
        i' i'' γM γN b₀ b₁ b₂ hb hgb hj).comp
      (tensorImageSemilinearConnectingCokernelMap.{uR, uS, uM, uN, vM, vN,
        u0, u1, u2, uH, v0, v1, v2, vH} σ f g hfg hg f' g' hfg' hg'
          i i' βM βN a₀ a₁ a₂ ha hga hi) =
    tensorImageSemilinearConnectingCokernelMap.{uR, uU, uM, uN, wM, wN,
      u0, u1, u2, uH, w0, w1, w2, wH} (τ.comp σ) f g hfg hg f'' g'' hfg'' hg''
        i i'' (γM.comp βM) (γN.comp βN) (b₀.comp a₀) (b₁.comp a₁) (b₂.comp a₂)
          (tensorImageSemilinearInputSquare_comp σ τ f f' f'' a₀ a₁ b₀ b₁ ha hb)
          (tensorImageSemilinearInputSquare_comp σ τ g g' g'' a₁ a₂ b₁ b₂ hga hgb)
          (tensorImageSemilinearInputSquare_comp σ τ i i' i'' βM βN γM γN hi hj) := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective z
  simp only [LinearMap.comp_apply, tensorImageSemilinearConnectingCokernelMap_mkQ]
  have hs := tensorImageSemilinearCokernelMap_comp σ τ f f' f'' i i' i''
    βM βN γM γN a₀ a₁ b₀ b₁ ha hb hi hj
  exact congrArg (tensorImageOriginalConnecting.{uU, wM, wN, w0, w1, w2, wH}
    f'' g'' hfg'' hg'' i'').range.mkQ (LinearMap.congr_fun hs y)

end MathlibExt.TensorImageSemilinearConnectingComposition
