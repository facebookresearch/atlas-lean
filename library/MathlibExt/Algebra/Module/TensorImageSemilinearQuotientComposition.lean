/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearComposition
public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalQuotients

/-!
# Ordered composition of actual semilinear original image-quotient maps

Fix σ:R→S and τ:S→T between arbitrary commutative rings. Three original
sources and coefficient maps have independent carrier worlds. Two
actual raw semilinear source and coefficient squares earn both input
squares for the literal composite ring map τ∘σ.

The original quotient maps then satisfy
\(\Psi_{T,\tau}\Psi_{T,\sigma}=\Psi_{T,\tau\circ\sigma}\).
The proof uses the original quotient representatives and earned image
composition, with no flatness, ring-map-surjectivity, faithful reader
or expected quotient comparison supplied.

Source: actual semilinear image composition and native quotient-map values.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageSemilinearQuotientComposition

open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearComposition
open MathlibExt.TensorCoefficientImageRows

universe uR uS uT uM uN vM vN wM wN u0 u1 v0 v1 w0 w1

variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [CommRing R] [CommRing S] [CommRing T]
variable (σ : R →+* S) (τ : S →+* T)
variable {M : Type uM} {N : Type uN} {M' : Type vM} {N' : Type vN}
variable {M'' : Type wM} {N'' : Type wN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
variable [AddCommGroup M''] [Module T M''] [AddCommGroup N''] [Module T N'']
variable {C₀ : Type u0} {C₁ : Type u1}
variable {D₀ : Type v0} {D₁ : Type v1} {E₀ : Type w0} {E₁ : Type w1}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup D₀] [Module S D₀] [AddCommGroup D₁] [Module S D₁]
variable [AddCommGroup E₀] [Module T E₀] [AddCommGroup E₁] [Module T E₁]

/-- The actual original semilinear image-quotient maps preserve ordered
composition across the literal composite ring map τ∘σ. Both composite
input squares are earned; all original quotient objects remain fixed.

Source: actual quotient values and original semilinear image-map composition. -/
theorem tensorImageSemilinearCokernelMap_comp
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁) (f'' : E₀ →ₗ[T] E₁)
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N') (i'' : M'' →ₗ[T] N'')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (γM : M' →ₛₗ[τ] M'') (γN : N' →ₛₗ[τ] N'')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (b₀ : D₀ →ₛₗ[τ] E₀) (b₁ : D₁ →ₛₗ[τ] E₁)
    (ha : a₁.comp f = f'.comp a₀) (hb : b₁.comp f' = f''.comp b₀)
    (hi : βN.comp i = i'.comp βM) (hj : γN.comp i' = i''.comp γM) :
    (tensorImageSemilinearCokernelMap τ f' f'' i' i'' γM γN b₀ b₁ hb hj).comp
      (tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ ha hi) =
    tensorImageSemilinearCokernelMap (τ.comp σ) f f'' i i'' (γM.comp βM) (γN.comp βN)
      (b₀.comp a₀) (b₁.comp a₁)
      (tensorImageSemilinearInputSquare_comp σ τ f f' f'' a₀ a₁ b₀ b₁ ha hb)
      (tensorImageSemilinearInputSquare_comp σ τ i i' i'' βM βN γM γN hi hj) := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (tensorImageSourceMap f i).range.mkQ_surjective y
  simp only [LinearMap.comp_apply, tensorImageSemilinearCokernelMap_mkQ]
  have hs := tensorImageSemilinearCoefficientMap_comp σ τ f f' f''
    βN γN a₀ a₁ b₀ b₁ ha hb
  exact congrArg (tensorImageSourceMap f'' i'').range.mkQ (LinearMap.congr_fun hs z)

end MathlibExt.TensorImageSemilinearQuotientComposition
