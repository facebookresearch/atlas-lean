/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalSquares

/-!
# Ordered composition of actual original semilinear image and kernel maps

Fix homomorphisms σ:R→S and τ:S→T of commutative rings. All three sets
of original modules have independent worlds. Two actual semilinear
source or coefficient squares earn their composite square for τ∘σ.

Native TensorProduct.map composes in this order. Its restrictions to
the original images and kernels consequently preserve the same ordered
composition, retaining the specified tensor rings and original values.
No tensor flatness, ring-map surjectivity or expected comparison is assumed.

Source: native semilinear tensor composition, original input squares and
actual restricted tensor-map values.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageSemilinearComposition

open MathlibExt.TensorImageSemilinearOriginalSquares

universe uR uS uT uM vM wM u0 u1 v0 v1 w0 w1 uN vN wN

variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [CommRing R] [CommRing S] [CommRing T]
variable (σ : R →+* S) (τ : S →+* T)
variable {M : Type uM} {M' : Type vM} {M'' : Type wM}
variable [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
variable [AddCommGroup M''] [Module T M'']
variable {C₀ : Type u0} {C₁ : Type u1}
variable {D₀ : Type v0} {D₁ : Type v1} {E₀ : Type w0} {E₁ : Type w1}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup D₀] [Module S D₀] [AddCommGroup D₁] [Module S D₁]
variable [AddCommGroup E₀] [Module T E₀] [AddCommGroup E₁] [Module T E₁]

/-- Two actual semilinear coefficient squares earn the composite input
square \((b_1a_1)f=f''(b_0a_0)\) for the literal ring map τ∘σ.
All six coefficient worlds remain independent.

Source: actual semilinear-map evaluation and the two original squares. -/
theorem tensorImageSemilinearInputSquare_comp
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁) (f'' : E₀ →ₗ[T] E₁)
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (b₀ : D₀ →ₛₗ[τ] E₀) (b₁ : D₁ →ₛₗ[τ] E₁)
    (ha : a₁.comp f = f'.comp a₀) (hb : b₁.comp f' = f''.comp b₀) :
    (b₁.comp a₁ : C₁ →ₛₗ[τ.comp σ] E₁).comp f =
      f''.comp (b₀.comp a₀ : C₀ →ₛₗ[τ.comp σ] E₀) := by
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun ha x
  have hy := LinearMap.congr_fun hb (a₀ x)
  change b₁ (a₁ (f x)) = f'' (b₀ (a₀ x))
  exact (congrArg b₁ hx).trans hy

/-- Actual semilinear image maps preserve ordered composition
\(\Psi_\tau\Psi_\sigma=\Psi_{\tau\circ\sigma}\). The composite
input square is earned and the original tensor image objects are retained.

Source: native TensorProduct.map_map and actual image-map values. -/
theorem tensorImageSemilinearCoefficientMap_comp
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁) (f'' : E₀ →ₗ[T] E₁)
    (β : M →ₛₗ[σ] M') (γ : M' →ₛₗ[τ] M'')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (b₀ : D₀ →ₛₗ[τ] E₀) (b₁ : D₁ →ₛₗ[τ] E₁)
    (ha : a₁.comp f = f'.comp a₀) (hb : b₁.comp f' = f''.comp b₀) :
    (tensorImageSemilinearCoefficientMap τ f' f'' γ b₀ b₁ hb).comp
      (tensorImageSemilinearCoefficientMap σ f f' β a₀ a₁ ha) =
    tensorImageSemilinearCoefficientMap (τ.comp σ) f f'' (γ.comp β)
      (b₀.comp a₀) (b₁.comp a₁)
      (tensorImageSemilinearInputSquare_comp σ τ f f' f'' a₀ a₁ b₀ b₁ ha hb) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  simp only [LinearMap.comp_apply, tensorImageSemilinearCoefficientMap_value,
    TensorProduct.map_map]

variable {N : Type uN} {N' : Type vN} {N'' : Type wN}
variable [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N']
variable [AddCommGroup N''] [Module T N'']

/-- Actual semilinear kernel maps preserve ordered composition
\(\kappa_\tau\kappa_\sigma=\kappa_{\tau\circ\sigma}\).
The composite source square is earned from the two original source
squares, with no supplied kernel comparison isomorphism.

Source: native tensor-map composition and actual kernel restriction values. -/
theorem tensorImageSemilinearKernelMap_comp
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N') (i'' : M'' →ₗ[T] N'')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (γM : M' →ₛₗ[τ] M'') (γN : N' →ₛₗ[τ] N'')
    (a : C₁ →ₛₗ[σ] D₁) (b : D₁ →ₛₗ[τ] E₁)
    (hi : βN.comp i = i'.comp βM) (hj : γN.comp i' = i''.comp γM) :
    (tensorImageSemilinearKernelMap τ i' i'' γM γN b hj).comp
      (tensorImageSemilinearKernelMap σ i i' βM βN a hi) =
    tensorImageSemilinearKernelMap (τ.comp σ) i i'' (γM.comp βM) (γN.comp βN) (b.comp a)
      (tensorImageSemilinearInputSquare_comp σ τ i i' i'' βM βN γM γN hi hj) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, tensorImageSemilinearKernelMap_value, TensorProduct.map_map]

end MathlibExt.TensorImageSemilinearComposition
